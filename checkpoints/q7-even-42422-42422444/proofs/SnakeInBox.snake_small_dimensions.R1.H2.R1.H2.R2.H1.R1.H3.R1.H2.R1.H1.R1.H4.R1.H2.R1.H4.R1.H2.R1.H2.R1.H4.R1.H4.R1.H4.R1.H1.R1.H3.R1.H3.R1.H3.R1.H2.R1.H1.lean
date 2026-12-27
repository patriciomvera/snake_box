import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s41084 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 7453340374375221149722) (lf 90117)) (node (lf 12013854883) (lf 14362001472) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1080987063388209216) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 1103509463195516966) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3539307) (lf 7969786164642314584102) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 819749698637578284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738501) (lf 1008922873220038740) (lf 14832738501) (lf 14832738501)) (node (lf 15906726061) (lf 1130531062973005892) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147925139) (lf 1008926172627337306) (lf 8781532989073698357310) (lf 12147925139)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 14967038163) (lf 1130507969201946632) (lf 14967038163) (lf 14967038163)) (node (lf 8121147447) (lf 7231979435594699227144) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618172539877081226) (lf 9150539909450900865052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029098) (lf 1053944574500143162) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690034775) (lf 1130491477735243802) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 8781478918390379118604) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3490121) (lf 7305739403486046912544) (lf 1335435)) (node (lf 125906229436549) (lf 16107044936) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768226848774) (lf 136347898544192) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726941351) (lf 1130531061228175402) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 85771235328007) (lf 8781623047872106397734) (lf 385035)) (node (lf 8707655931444491223180) (lf 1116987273641525292) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16175079569) (lf 1080981566769725526) (lf 16175079569) (lf 16175079569)) (node (lf 69826438324303) (lf 1103509465611436106) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1499283) (lf 116558702215196) (lf 8191327255104513048646) (lf 1499283)) (node (lf 9002839869819446395028) (lf 1053941277307781172) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865737) (lf 1130488178260787212) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 6051198665889813790732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914654638221) (lf 1053928083168247836) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956091) (lf 8634058113476532584506) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373598) (lf 1103472079396962336) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244315) (lf 7969687075554907602964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 6789167521225479897124) (lf 4630814725)) (node (lf 126455515504802) (lf 125358687682646) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729259970569) (lf 1053965465221333064) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 1130534360165761072) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 1032203) (lf 8781478938181588418608) (lf 3288473613)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 1035951068054077536) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 5903588682303826657288) (lf 7584210993) (lf 7584210993))) (node (node (lf 1515657) (lf 810733703289798684) (lf 1515657) (lf 1515657)) (node (lf 12819292327) (lf 963870381587300406) (lf 12819292327) (lf 12819292327)) (node (lf 1794139) (lf 1130512367516958732) (lf 1794139) (lf 1794139)) (node (lf 2007229) (lf 6789095450437302304780) (lf 2007229) (lf 2007229))) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 123151745351744) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181475939) (lf 1130534359092019232) (lf 7181475939) (lf 7181475939)) (node (lf 3211559) (lf 7305739396888977145876) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 7969849213937586257956) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 15301853284) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053954476615417994) (lf 8634085144969901506636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1630361895557480490) (lf 1130514569895690302) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1220755) (lf 981886982677020730) (lf 7969876246530466807864) (lf 1220755)) (node (lf 132503030849709) (lf 1008905279020466228) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 1117024657439916144) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056439) (lf 8560027915313891016712) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 981870486714056732) (lf 50031738724379) (lf 50031738724379)) (node (lf 136351858475188) (lf 981884782781349942) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029675162) (lf 1130500273425743892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 925793) (lf 8191093036038052151308) (lf 925793) (lf 925793))) (node (node (lf 10625756967207516225552) (lf 125356540198966) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 1117009263874179136) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 1130525563267301412) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309873) (lf 7453205266386399789082) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155655) (lf 3326271) (lf 7969903251635556663322) (lf 155655)) (node (lf 8338730055520019054755) (lf 15435874368) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182341) (lf 1080989262411497536) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1130500274902138922) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112710479126669) (lf 3342703) (lf 7453313359374526644262) (lf 112710479126669)) (node (lf 103915460059301) (lf 8633913990591875072044) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480269) (lf 1080980467258097748) (lf 15906480269) (lf 15906480269)) (node (lf 15906676941) (lf 1103500669249847366) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 119856096591962) (lf 8781541996272953114686) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 9150548929844295155764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16577716439) (lf 1130512367248523272) (lf 16577716439) (lf 16577716439)) (node (lf 7986798679) (lf 8560145008904202862600) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 8486484144393913319452) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 954865381221662778) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1130496975293464602) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 8560145011103226118156) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3260747) (lf 8560118000500578123808) (lf 1597603)) (node (lf 1026919682161262724) (lf 125358016593996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15436669122) (lf 1008922871206674504) (lf 15436669122) (lf 15436669122)) (node (lf 9076870068535266394278) (lf 1130507971886301232) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 810733698323546123) (lf 7010591503803715354666) (lf 647215)) (node (lf 1433647) (lf 8486421102795223040044) (lf 1433647) (lf 1433647)) (node (lf 131956429389968) (lf 1008926171754922074) (lf 131956429389968) (lf 131956429389968)) (node (lf 110621361574202983892762670) (lf 1103503968992739416) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1761463) (lf 10470015004) (lf 8560262138778398425162) (lf 1761463)) (node (lf 34638441930791) (lf 837769591081353270) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900407449987498056) (lf 1130493675819008012) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1121531563521933496) (lf 6789068428839538032652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8117288054694580748428) (lf 100067101294636) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705591) (lf 1026922978078392378) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018337) (lf 1103478676466827296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440925) (lf 7231844334202947633172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221568645) (lf 3490135) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 50032947060803) (lf 1117018059967332424) (lf 50032947060803) (lf 50032947060803)) (node (lf 136904835916005) (lf 1103490772705525816) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9731940489) (lf 819754097556504628) (lf 8560145030894435418160) (lf 9731940489)) (node (lf 12819226795) (lf 1116987274044571692) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 1117015861346893920) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 5682263782215928414216) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416458901) (lf 9150404801462079504412) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 1035927976698970166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224209946) (lf 1103503963892465676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1126034063100707004) (lf 7453178237092054122508) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1302683) (lf 117659824472116) (lf 1302683) (lf 1302683)) (node (lf 4362592305) (lf 8456306752) (lf 4362592305) (lf 4362592305)) (node (lf 15369789635) (lf 1130496975964553252) (lf 15369789635) (lf 15369789635)) (node (lf 3326247) (lf 7453340371076686266388) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9664798852) (lf 3391845) (lf 8191237164420267802660) (lf 9664798852)) (node (lf 6862972516324592599178) (lf 15436071014) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 1103509464806129726) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1269907) (lf 1116994971498381370) (lf 8191246182614638837816) (lf 1269907)) (node (lf 1080961229026328720) (lf 1116991671687970868) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056419) (lf 6789194527430081380360) (lf 2056419) (lf 2056419))) (node (node (lf 85232590957989897477251082) (lf 1080949679992602652) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 9150639002936354357302) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305051) (lf 1130507970007253012) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 7010528436916257636364) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 12214845494) (lf 15100813469) (lf 15100813469)) (node (lf 14161633475) (lf 1035945568885194816) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 1130496976098770982) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473717) (lf 7969732114849716273178) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 6789149504627947126816) (lf 548883)) (node (lf 10773132750418740527108) (lf 1032256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276495052932) (lf 1080990361923141696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777063) (lf 1103489672254357546) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7526974222789667537028) (lf 3424627) (lf 8781478932684030279718) (lf 7526974222789667537028)) (node (lf 103915728511141) (lf 1008900880973955116) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 8412724221582542372950) (lf 6375989323) (lf 6375989323)) (node (lf 1957999) (lf 1103509465343000646) (lf 1957999) (lf 1957999))) (node (node (lf 12147925125) (lf 126452293746699) (lf 8781623061066245931070) (lf 12147925125)) (node (lf 1387139475112869908) (lf 981883683269722164) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 53332287348821) (lf 1103503963624030216) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 8560172030501967134728) (lf 16712130775) (lf 16712130775))) (node (node (lf 1279038238836817932) (lf 9150593952646429409308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 1080966172667084858) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424395685918) (lf 1130511268944838682) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260687) (lf 7969885229540465754124) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3440973) (lf 7969849211738563002400) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 119860995244116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 981902372551442504) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1130512369932877872) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 1053928081825431563) (lf 7969885246033140170794) (lf 1433745)) (node (lf 7449485359) (lf 8412679162496524402732) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1035947769519194202) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 1130534362850115672) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 117659959279762) (lf 8412490002516081475612) (lf 117659959279762) (lf 117659959279762)) (node (lf 11437512784544503578662) (lf 8264979114614571089974) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930391) (lf 1103478675124649996) (lf 136904298930391) (lf 136904298930391)) (node (lf 2056427) (lf 7453151215494289850380) (lf 2056427) (lf 2056427))) (node (node (lf 8117414157133615890572) (lf 117659287601196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 96114251522628260181950494) (lf 8855491099955487916090) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101321433) (lf 1103489671583268896) (lf 15101321433) (lf 15101321433)) (node (lf 3178785) (lf 7231862348601457147924) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 3359067) (lf 7010591500505180471332) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 125359358771296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 126452293746760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 1103503966845255736) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10805715081) (lf 1026919677798285323) (lf 8560181059691454447664) (lf 10805715081)) (node (lf 16040583343) (lf 8264961099116549947444) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1117018060370149476) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 811091) (lf 5903651732698609958920) (lf 811091) (lf 811091))) (node (node (lf 14564139157) (lf 7527109337371195686940) (lf 14564139157) (lf 14564139157)) (node (lf 66524816023607) (lf 100064014368822) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1103512759985618956) (lf 121510733439179) (lf 121510733439179)) (node (lf 69826438225983) (lf 7010483400919983849484) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1826975) (lf 131953475846196) (lf 1826975) (lf 1826975)) (node (lf 4362477601) (lf 1053954470104891456) (lf 4362477601) (lf 4362477601)) (node (lf 15504007331) (lf 1103486373316771876) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 8191237155624174780436) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3539301) (lf 8781541981979301953572) (lf 352267)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 182524098150412) (lf 1117004866230616140) (lf 182524098150412) (lf 182524098150412)) (node (lf 9224444023324234498250) (lf 1130512371275055172) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161240211) (lf 119856096297024) (lf 8560199078488010473528) (lf 14161240211)) (node (lf 3691421747) (lf 1008905279020531764) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1859763) (lf 8560081958509419560968) (lf 1859763) (lf 1859763))) (node (node (lf 120407060603027) (lf 963856087936204828) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 102259413745722) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 1103492969312894996) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 46734412161093) (lf 1008926169741606976) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497435301) (lf 1130507971215212582) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408183) (lf 7969759136447480545306) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7305703374689027883040) (lf 1204357)) (node (lf 125906229436579) (lf 15033172040) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 1117021358502264896) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526599) (lf 1130514568553513002) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 3187075) (lf 8560145025396877279270) (lf 253969)) (node (lf 103915460010125) (lf 1116987273641459756) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1008923972731666518) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574823) (lf 1103500669518282826) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117108525670533) (lf 98966515908636) (lf 8560181070686570725444) (lf 117108525670533)) (node (lf 99517816152213) (lf 1008905281033994292) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1130534357481406472) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8191327221019652587528) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1026906485403975708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 8265096210403906191418) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 1130525562596212762) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195157) (lf 6789095454835348815892) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 7969903254934091546656) (lf 2483134469)) (node (lf 127005338427555) (lf 136353669906516) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 117656200593480) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243913) (lf 1103503966308384816) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95668115996810) (lf 524299) (lf 7231952435987167510576) (lf 95668115996810)) (node (lf 4228243495) (lf 1008900882987483180) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 1117012562812010586) (lf 14295916739) (lf 14295916739)) (node (lf 131957436235950) (lf 1103512766159634536) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1777813) (lf 774704906270769180) (lf 1777813) (lf 1777813)) (node (lf 12416639143) (lf 9150422830154240180278) (lf 12416639143) (lf 12416639143)) (node (lf 15101272277) (lf 1130507969470382092) (lf 15101272277) (lf 15101272277)) (node (lf 2056413) (lf 8781316788803793485836) (lf 2056413) (lf 2056413))) (node (node (lf 6375612447) (lf 128654404042796) (lf 6375612447) (lf 6375612447)) (node (lf 105015844192430) (lf 112155286896704) (lf 105015844192430) (lf 105015844192430)) (node (lf 15101272225) (lf 1103500666699710496) (lf 15101272225) (lf 15101272225)) (node (lf 3293473) (lf 8781397857995132813332) (lf 3293473) (lf 3293473)))) (node (node (node (lf 319495) (lf 3539291) (lf 8191183121224739258404) (lf 319495)) (node (lf 102816082665643) (lf 126459138850916) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 136347898544200) (lf 120410282221763) (lf 120410282221763)) (node (lf 1925227) (lf 1130534360702631992) (lf 1925227) (lf 1925227))) (node (node (lf 1319057) (lf 1008906381418037302) (lf 7969849224932702535736) (lf 1319057)) (node (lf 11215908654132681342992) (lf 98960878862388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 1117019159881777254) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 6789122469836043321352) (lf 2056437) (lf 2056437))) (node (node (lf 972878685320413320) (lf 837755301054070812) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12416639157) (lf 954863185017077814) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066907) (lf 1103469879568367636) (lf 122610245066907) (lf 122610245066907)) (node (lf 1040449) (lf 6789140486433576091660) (lf 1040449) (lf 1040449))) (node (node (lf 53330676293661) (lf 12214337590) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 1008922871206674496) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 6789122479731647971354) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1400971) (lf 3359083) (lf 8560262117887677497380) (lf 1400971)) (node (lf 24741897609229) (lf 7822230229749414133804) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980237) (lf 9150548947436481200212) (lf 13758980237) (lf 13758980237)) (node (lf 9224444022773874507946) (lf 1130522266879852612) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182836931262867980292) (lf 8456241163) (lf 8781695115361749106744) (lf 10182836931262867980292)) (node (lf 12550840499) (lf 7896161325630509187124) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881991) (lf 1103478674856214536) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 7969822176946659196936) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 1116978477548503068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103916399583387) (lf 981886979388473402) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 1103509461987557396) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 136351925076026) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 119855223881792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 1130512369261789222) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359035) (lf 7305739400187512029210) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3162431) (lf 7969849208440028119066) (lf 155653)) (node (lf 15235080355) (lf 14630469696) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1117015860944044096) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1130531060959739942) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 7010591501604692099110) (lf 81000833945388945089052676)) (node (lf 103915728511147) (lf 837764092986343468) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906480325) (lf 9150611997831264501844) (lf 15906480325) (lf 15906480325)) (node (lf 16175177957) (lf 1103512763743715396) (lf 16175177957) (lf 16175177957))) (node (node (lf 14295408787) (lf 1035947770391609434) (lf 7969885257028256448574) (lf 14295408787)) (node (lf 12282388627) (lf 954862085505450036) (lf 12282388627) (lf 12282388627)) (node (lf 14430134471) (lf 1103489669972656136) (lf 14430134471) (lf 14430134471)) (node (lf 8523800679) (lf 7305766411889671651336) (lf 8523800679) (lf 8523800679))) (node (node (lf 1286173) (lf 954848891365916700) (lf 1286173) (lf 1286173)) (node (lf 9224227824150620029082) (lf 1080966172667019322) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 1103472078994309146) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195149) (lf 7231979437793722482700) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3162443) (lf 7453313356075991760928) (lf 1597579)) (node (lf 810742502000967812) (lf 16643981384) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 98531217821735768159698950) (lf 1008918473160097864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385031) (lf 100064886702087) (lf 7010555475006696325162) (lf 385031)) (node (lf 8707709976289488486540) (lf 94566456295468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16107962572) (lf 1117010363788755030) (lf 16107962572) (lf 16107962572)) (node (lf 110620845065368920025317422) (lf 1130531063375659082) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1761427) (lf 123155772080156) (lf 8560262136579375169606) (lf 1761427)) (node (lf 9002857884217955877012) (lf 1080962875072053300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769417) (lf 1103469879031496716) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456441) (lf 6124985642184786214924) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682637) (lf 1080949680932519964) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823350956087) (lf 981886981804605498) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269340830) (lf 1130493677161185312) (lf 123160269340830) (lf 123160269340830)) (node (lf 3277083) (lf 6051252713483388846100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9463472261) (lf 3539285) (lf 7010528450110397169700) (lf 9463472261)) (node (lf 126456052375714) (lf 131955757547606) (lf 126456052375714) (lf 126456052375714)) (node (lf 57730333745161) (lf 1117015860944044104) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 1103486374658949176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731785) (lf 1138814) (lf 7231979457584931782704) (lf 2214731785)) (node (lf 12819243183) (lf 1035922480751755308) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 9150639026026098540640) (lf 14698569923) (lf 14698569923)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 1777801) (lf 6863008536317934354460) (lf 1777801) (lf 1777801)) (node (lf 135802505322663) (lf 981884780365217846) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 1103492968776024076) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 7010456379322219577356) (lf 1941725) (lf 1941725))) (node (node (lf 1319071) (lf 12080119860) (lf 1319071) (lf 1319071)) (node (lf 35738356228145) (lf 125351037042752) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181492323) (lf 1103473179177041956) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7969822183543728963604) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 7305793448880598712356) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 128658296356966) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053962173263995018) (lf 9150593979034708475980) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13355938164155175485482) (lf 1103500668712976446) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10403094675) (lf 1008908577555300363) (lf 8560172056890246201400) (lf 10403094675)) (node (lf 132503030833297) (lf 1026919677798383668) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 1103458883646619656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023651) (lf 8781388844198808289288) (lf 2023651) (lf 2023651))) (node (node (lf 50031738740763) (lf 1008892084880932892) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1008906380545622070) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1103483073708097556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 925761) (lf 8560027917512914272268) (lf 925761) (lf 925761))) (node (node (lf 10805829789) (lf 126456051843126) (lf 10805829789) (lf 10805829789)) (node (lf 13624729795) (lf 116556688949312) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 1103509463061299236) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3375413) (lf 7969714100451206758426) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 8781623041275036631066) (lf 286731)) (node (lf 1351717) (lf 15704342592) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839618) (lf 1117018059967332416) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608643271) (lf 1103483075184492586) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479093893) (lf 3482023) (lf 7969822193439333613606) (lf 112710479093893)) (node (lf 95119232770189) (lf 837764097147093036) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 1117009264277127252) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 1130522267014070342) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 1026943867054456843) (lf 7969903271426765963326) (lf 10537312389)) (node (lf 1482805) (lf 963869284760207412) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 1130514566271811592) (lf 16577650887) (lf 16577650887)) (node (lf 7986798647) (lf 8781505937789120135176) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 8634058096983858167836) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107381) (lf 981886979388538938) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451359) (lf 1130500273828397082) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383)))) (node (node (node (lf 873787397950750852) (lf 3293515) (lf 8781478929385495396384) (lf 873787397950750852)) (node (lf 8412526040113556504708) (lf 136353133035596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121538) (lf 1053958868151468104) (lf 126458200121538) (lf 126458200121538)) (node (lf 8781695141208057757862) (lf 1103489672657010736) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 8560118005998136262698) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 918828890439909420) (lf 3288719403) (lf 3288719403)) (node (lf 16107962512) (lf 1026940570264436826) (lf 16107962512) (lf 16107962512)) (node (lf 132507192090855) (lf 1103509466550960216) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12282224787) (lf 6862963500321660567580) (lf 8560289168072744091736) (lf 12282224787)) (node (lf 93696104730989123407855654) (lf 7822257256844736544822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 1130494775330652172) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531563521802424) (lf 7010429357724455305228) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8117414157133615939732) (lf 11543248940) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823216705583) (lf 8634112156672061128762) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338081) (lf 1130500274231050272) (lf 6510338081) (lf 6510338081)) (node (lf 3473693) (lf 7305631310497920057364) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 7305703376888051138596) (lf 10000375941)) (node (lf 32438747504683) (lf 126458467762266) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 125352782102600) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 1103492971728814136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 837768490630152203) (lf 7305793455477668479024) (lf 10805715085)) (node (lf 16040452267) (lf 819754092523339828) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 9150639028225121796196) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177905) (lf 5903624711100845686792) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563942549) (lf 819740902544556060) (lf 14563942549) (lf 14563942549)) (node (lf 1515577) (lf 1053942375476887606) (lf 1515577) (lf 1515577)) (node (lf 1558295504352788506) (lf 1130525561656688652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523735135) (lf 7969687071156861091852) (lf 8523735135) (lf 8523735135))) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 4362592289) (lf 954875276826345536) (lf 4362592289) (lf 4362592289)) (node (lf 15369789603) (lf 1103478676735262756) (lf 15369789603) (lf 15369789603)) (node (lf 3162411) (lf 7969849205141493235732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3424613) (lf 7969885242734605287460) (lf 1138699)) (node (lf 8633859947400709554314) (lf 131957099724906) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1026932873683042380) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 1130531062570352702) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1466515) (lf 102263910547514) (lf 8560181064089500958776) (lf 1466515)) (node (lf 131953275027600) (lf 98964502741044) (lf 131953275027600) (lf 131953275027600)) (node (lf 9003002018649834291348) (lf 1130488177992351752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897410068490) (lf 1116978477548437532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 1053942376819408950) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853205) (lf 1103489670777962516) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 15100813457) (lf 12482773050) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 1080981565829988416) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 1130500274633703462) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506485) (lf 6789149501329412243482) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 7969741125347505913888) (lf 548899)) (node (lf 10773348923200854310916) (lf 13690830920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1117019159478976576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805324288199) (lf 1130511270018580522) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046280383705464964) (lf 3506547) (lf 7231979452087373643814) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 1026915279751872556) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 8634085150467459645526) (lf 7449731147) (lf 7449731147)) (node (lf 62129856929895) (lf 1130531063107223622) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295408773) (lf 131949851967499) (lf 8560289153779092930622) (lf 14295408773)) (node (lf 1387137825643986964) (lf 8412724202890844700724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106603593) (lf 1130525561388253192) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130743) (lf 7969885227341442498568) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397525) (lf 1008892086894460956) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058205) (lf 1116994970222919738) (lf 12685058205) (lf 12685058205)) (node (lf 105785658223678075989245982) (lf 1130512368456482842) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293455) (lf 8560262104693537964044) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 8560145022098342395936) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 123159530176596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259987013) (lf 1008923970718318664) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130514568956166192) (lf 1908841) (lf 1908841))) (node (node (lf 1302667) (lf 11543863340) (lf 7969903260431649685546) (lf 1302667)) (node (lf 3154468903) (lf 963864886713696300) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 8855491117547673960538) (lf 6107619411) (lf 6107619411)) (node (lf 131957436268774) (lf 1103509466953613406) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1319061) (lf 8486276978811053899804) (lf 1319061) (lf 1319061)) (node (lf 12416639155) (lf 8412553067204515938358) (lf 12416639155) (lf 12416639155)) (node (lf 15101272279) (lf 1130500272888872972) (lf 15101272279) (lf 15101272279)) (node (lf 2056411) (lf 7969660049559096819724) (lf 2056411) (lf 2056411))) (node (node (lf 1302559) (lf 123156845821996) (lf 1302559) (lf 1302559)) (node (lf 105015911309487) (lf 1053944575842664506) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321377) (lf 1130511269347491872) (lf 15101321377) (lf 15101321377)) (node (lf 3211553) (lf 7969732111551181389844) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 3440987) (lf 7305739405685070168100) (lf 13221666949)) (node (lf 90068884532267570048622602) (lf 126458870415456) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 1080992560946430024) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355080093924) (lf 1130525564609478712) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456905) (lf 1053941275965161483) (lf 8560262124484747264048) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 819754096684089396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522515988) (lf 9150639029324633423974) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 679987) (lf 6789095448238279049224) (lf 679987) (lf 679987))) (node (node (lf 12416458889) (lf 8043618171436002656284) (lf 12416458889) (lf 12416458889)) (node (lf 66524816023605) (lf 100064014434358) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439131) (lf 1130534357749841932) (lf 121510733439131) (lf 121510733439131)) (node (lf 1040505) (lf 7231844329804901122060) (lf 1040505) (lf 1040505))) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (node (lf 1597507) (lf 1117004865827602496) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 1130507971080994852) (lf 15772442819) (lf 15772442819)) (node (lf 3326251) (lf 8191327227616722354196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 614411) (lf 3408231) (lf 7969903257133114802212) (lf 614411)) (node (lf 1417261) (lf 16107159664) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 8265105231896812109908) (lf 13758980293) (lf 13758980293)) (node (lf 9224444023324234498218) (lf 1103492972534120516) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1220629) (lf 123154631229504) (lf 8191327247407931654200) (lf 1220629)) (node (lf 3959857203) (lf 1116991671688036404) (lf 3959857203) (lf 3959857203)) (node (lf 12618104419557713788998) (lf 1130494775062216712) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1728691) (lf 7010591485112017682440) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 981870486714122268) (lf 120409073885339) (lf 120409073885339)) (node (lf 105016045559963) (lf 918836583665762362) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 1103500665894404116) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 7969786150348663422988) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 126456320278586) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 1053962166686400576) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229124) (lf 1103489671985922086) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424567) (lf 7969786158045244817434) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 7969786161343779700768) (lf 1335429)) (node (lf 99517413499013) (lf 15301640264) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 128651317035072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143526567) (lf 1130522265135022122) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 3219847) (lf 7969885243834116915238) (lf 385041)) (node (lf 130303739076749) (lf 94566456229932) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079629) (lf 1026938371241181270) (lf 16175079629) (lf 16175079629)) (node (lf 62129856897071) (lf 1130522267282505802) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117110136283269) (lf 100066027552796) (lf 8781541999571487998020) (lf 117110136283269)) (node (lf 101716973625493) (lf 1026919679543509044) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882121) (lf 1103463281961631756) (lf 66526426882121) (lf 66526426882121)) (node (lf 1117028512710705334) (lf 8560262102494514708488) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 103914386186389) (lf 8634112140179386712092) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244535) (lf 954865384040333370) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 1103509462390210586) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 7010456383720266088468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 8560262115688654241824) (lf 4630618117)) (node (lf 127005875298467) (lf 14228111444) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259986953) (lf 1008926169741606984) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 1130525564072607792) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 1138752) (lf 7305739412282139934768) (lf 1187857)) (node (lf 7449468967) (lf 8486529189186280128556) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 1130534363923857512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1319049) (lf 810733699129049116) (lf 1319049) (lf 1319049)) (node (lf 16577405111) (lf 837769594705231926) (lf 16577405111) (lf 16577405111)) (node (lf 16711885013) (lf 1103489670241091596) (lf 16711885013) (lf 16711885013)) (node (lf 2056381) (lf 5903651734897633214476) (lf 2056381) (lf 2056381))) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192414) (lf 116553870278720) (lf 105015844192414) (lf 105015844192414)) (node (lf 1013431976714764448) (lf 1130525562998865952) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195173) (lf 7969759133148945661972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3162463) (lf 8560118002699601379364) (lf 581639)) (node (lf 129204361732267) (lf 128658162139236) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206375243971) (lf 9150539935839179931724) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076604459) (lf 1103489673596534846) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1450129) (lf 100064887291958) (lf 8560145035292481929272) (lf 1450129)) (node (lf 11216124826914795126800) (lf 918833285130879028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 9150666053121420951658) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007267) (lf 7969714090555602108424) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 85766739329052) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 8265105215404137693238) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 1130491477332590612) (lf 122610245001371) (lf 122610245001371)) (node (lf 991345) (lf 7010501415318493364236) (lf 991345) (lf 991345))) (node (node (lf 10625612834976808796176) (lf 116560447045686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 1026937269984591936) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 1103492970386636836) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1663115) (lf 3441003) (lf 8781623046772594769956) (lf 1663115)) (node (lf 26941055082509) (lf 810742499382820908) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793849541) (lf 963886876946251860) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177963) (lf 1103503967650562116) (lf 16175177963) (lf 16175177963))) (node (node (lf 10182981046450943836164) (lf 9329164352) (lf 7305793463174249873470) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 8265096207105371308084) (lf 12148170915) (lf 12148170915)) (node (lf 14967054551) (lf 1130500272620437512) (lf 14967054551) (lf 14967054551)) (node (lf 2007253) (lf 8191183105831576469512) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 85770363273244) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 1008908577555349562) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 1130531059751780372) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 7305739392490930634764) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 12483280954) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1026943867054456896) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1130514568285077542) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 7969822186842263846938) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3244351) (lf 8560145018799807512602) (lf 286725)) (node (lf 12013887651) (lf 15033172032) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 123153758814272) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 1103512761730449446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 837764093523214380) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758931085) (lf 1026937271729553492) (lf 13758931085) (lf 13758931085)) (node (lf 16175177933) (lf 1130534361507938372) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626131) (lf 1053962166686400519) (lf 8191246185913173721150) (lf 99516339626131)) (node (lf 12550824099) (lf 8043744285419708792884) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1130511267736879112) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800663) (lf 7969849198544423469064) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888236565) (lf 9150548916650155622428) (lf 18143888236565) (lf 18143888236565)) (node (lf 9224227824150619963546) (lf 1116994970222854202) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825498701911) (lf 1130493676758532122) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244301) (lf 7453340366678639755276) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3195211) (lf 7969822190140798730272) (lf 1335443)) (node (lf 1026919682631049378) (lf 1032264) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 127008023044291) (lf 112158642372680) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 1103483075587145776) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 9328656391) (lf 7969786166841337839658) (lf 385055)) (node (lf 8707709974640019669132) (lf 8265060173910305767468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15034056848) (lf 8412724223781565628506) (lf 15034056848) (lf 15034056848)) (node (lf 110621361578709332567638062) (lf 1103512764146368586) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1499295) (lf 125354795368476) (lf 8781623065464292442182) (lf 1499295)) (node (lf 9002857885867424645268) (lf 1116991672091082804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210438565960) (lf 1130491476795719692) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136904835801273) (lf 6272559594774731063308) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914386137229) (lf 1116978477951549468) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823350956063) (lf 9150593969139103825978) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610177982622) (lf 1130494776672829472) (lf 122610177982622) (lf 122610177982622)) (node (lf 3293467) (lf 6789122476433113088020) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 7969759141945038684196) (lf 10000343173)) (node (lf 126456052433063) (lf 136353804124246) (lf 126456052433063) (lf 126456052433063)) (node (lf 12101532535098123534404) (lf 123153758814280) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 13282196222757368004680) (lf 1130507972423172152) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3288473609) (lf 837764098019508268) (lf 7305766433879904206896) (lf 3288473609)) (node (lf 16040468655) (lf 1053936879261270060) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 1053965466563592288) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074417) (lf 7231754255613330292744) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1777849) (lf 819740898383806492) (lf 1777849) (lf 1777849)) (node (lf 16577454263) (lf 1008906378532094006) (lf 16577454263) (lf 16577454263)) (node (lf 1558297154224275530) (lf 1130514566540247052) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1941693) (lf 7231817308207136849932) (lf 1941693) (lf 1941693))) (node (node (lf 12819112095) (lf 12080185396) (lf 12819112095) (lf 12819112095)) (node (lf 35738356228129) (lf 131948912115776) (lf 35738356228129) (lf 35738356228129)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 8560117993903508357140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989884648439812) (lf 3514795) (lf 7453367401470543560740) (lf 1188989884648439812)) (node (lf 129205167055019) (lf 131956831289446) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1008918475173527628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407546245323) (lf 1130522266477199422) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 12013707411) (lf 1053944574500093963) (lf 8781532985775163473976) (lf 12013707411)) (node (lf 97318457409680) (lf 1053941275965259828) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002018649834406036) (lf 1130480481410842632) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023635) (lf 6789149491433807593480) (lf 2023635) (lf 2023635))) (node (node (lf 85231410240267290920763402) (lf 1026906483658850332) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 1026920779055136822) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224362949183415074970) (lf 1130504671472320532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 794689) (lf 6789149493632830849036) (lf 794689) (lf 794689))) (node (node (lf 15100813471) (lf 128655075131446) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 981902372551442496) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425541) (lf 1103512761596231716) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391797) (lf 8191075029336124031002) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 6789140497428692369440) (lf 548875)) (node (lf 55528894341157) (lf 16107044928) (lf 55528894341157) (lf 55528894341157)) (node (lf 954875284410613892) (lf 125352782102592) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643239) (lf 1130504672948715562) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552966797) (lf 3359091) (lf 8191183122324250886182) (lf 112711552966797)) (node (lf 130303739125925) (lf 918828887084367916) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 8412697199984778100822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 1103503967784779846) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147990677) (lf 1053965465221333003) (lf 8191327250706466537534) (lf 12147990677)) (node (lf 31339638464533) (lf 8265123228703135580212) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 1103500665089097736) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7305793433487435923464) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635348) (lf 9150566931048665137180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 1008908577555415098) (lf 12685107373) (lf 12685107373)) (node (lf 105784551419033653416149022) (lf 1130507970409906202) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211535) (lf 7969876222341210996748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3342667) (lf 7231979448788838760480) (lf 1089541)) (node (lf 1026919682631049348) (lf 13691240524) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15436792007) (lf 1117009263874179144) (lf 15436792007) (lf 15436792007)) (node (lf 9076843046387410583718) (lf 1130511270421233712) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 85766202163207) (lf 7969849217236121141290) (lf 1187979)) (node (lf 3288719399) (lf 9150539918246993887276) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8634112174264247173210) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 1130531064315183192) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14429905043) (lf 774704902110019612) (lf 8781695132953935151192) (lf 14429905043)) (node (lf 11437512784544570728498) (lf 7896044233139708969014) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 136903762043093) (lf 1103475376589717516) (lf 136903762043093) (lf 136903762043093)) (node (lf 9187586568371679461560) (lf 7231790286609372577804) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8117414157133615939724) (lf 11543314476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96111964126363120197550110) (lf 8855473085556978401338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288929) (lf 1103483074513403936) (lf 6510288929) (lf 6510288929)) (node (lf 3490077) (lf 7969714097152671875092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074117765) (lf 3227993) (lf 7969786163542802956324) (lf 11074117765)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 1053968763756265544) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803301) (lf 1130514569493037112) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456909) (lf 98960341893131) (lf 7969876242132420296752) (lf 11879456909)) (node (lf 12819226791) (lf 7822239241346715402292) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 1053967665586847844) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175145137) (lf 6789068426640514777096) (lf 16175145137) (lf 16175145137))) (node (node (lf 12416360585) (lf 837755296893321244) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558581) (lf 1080963973643763766) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610379350219) (lf 1103509461450686476) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523735103) (lf 6051252709085342334988) (lf 8523735103) (lf 8523735103))) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (node (lf 35737953509409) (lf 1008918473160097856) (lf 35737953509409) (lf 35737953509409)) (node (lf 15772475619) (lf 1130500274499485732) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 8560145015501272629268) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3457381) (lf 8191246171619522560036) (lf 106507)) (node (lf 8633913991695816810634) (lf 136355146301546) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 182524098199620) (lf 9150639015030982262860) (lf 182524098199620) (lf 182524098199620)) (node (lf 131407411765419) (lf 1130534361105285182) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1728659) (lf 112159514787904) (lf 8781541992974418231352) (lf 1728659)) (node (lf 131953275011216) (lf 954862082686779444) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 1103469878763061256) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 7305703361494888349704) (lf 2056371) (lf 2056371))) (node (node (lf 120407194837147) (lf 85770363207708) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 1080963974583681078) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 1103490770289606676) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 7969759128750899150860) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821505680) (lf 12482838586) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 1117010363385823296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 1103483074916057126) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522869) (lf 7969741122048971030554) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 6789167519026456641568) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 14227767368) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 126452293746752) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805324288167) (lf 1103490771766001706) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7305766428382346068006) (lf 7527046286980976582794)) (node (lf 103915728511117) (lf 1053936877918748716) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8855446079352376918102) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574827) (lf 1103512763877933126) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14295670933) (lf 136348771008632) (lf 8781695118660283990078) (lf 14295670933)) (node (lf 1387139475112755220) (lf 8855446060660679245876) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882133) (lf 1103509461182251016) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 8560181037701221892104) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397517) (lf 8634103132980131954716) (lf 88521223397517) (lf 88521223397517)) (node (lf 12684992669) (lf 102263037689914) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195735) (lf 1130514567479771162) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326223) (lf 5903651739295679725588) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7969876233336327274528) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 125358553464916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1053959967663112264) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 1103500667773452336) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 12214951990) (lf 8191327239711350259754) (lf 1433739)) (node (lf 4228243499) (lf 8486484153190006341676) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 1053962168028708954) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317913796782) (lf 1130531064717836382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1220745) (lf 8633850931400998748188) (lf 1220745) (lf 1220745)) (node (lf 105015777091751) (lf 8486340043499488362550) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885015) (lf 1103483073171226636) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 8191020978444014092300) (lf 2056379) (lf 2056379))) (node (node (lf 2214846491) (lf 125355869110316) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309471) (lf 1080966173606936634) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305049) (lf 1130512368859136032) (lf 15101305049) (lf 15101305049)) (node (lf 3244321) (lf 8191093040436098662420) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 3473755) (lf 7453313358275015016484) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 136354475212896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 128651317035080) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549880550) (lf 1103509464403476536) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1187977) (lf 100064886784054) (lf 7231979461982978293816) (lf 1187977)) (node (lf 1450033) (lf 837768491032854580) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 9150666050922397696102) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1666396739890462770) (lf 7010456377123196321800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563942537) (lf 8633913981795782049820) (lf 14563942537) (lf 14563942537)) (node (lf 1405189058262908980) (lf 8265060179407863906358) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 121510733373595) (lf 1103466581033435156) (lf 121510733373595) (lf 121510733373595)) (node (lf 1040497) (lf 7305631306099873546252) (lf 1040497) (lf 1040497))) (node (node (lf 1318945) (lf 12080627764) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 112158642372672) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 1103489671851704356) (lf 15772442787) (lf 15772442787)) (node (lf 3440941) (lf 8560262109091584475156) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1155211) (lf 3539303) (lf 8191264186018032074788) (lf 1155211)) (node (lf 26941055131685) (lf 16644030584) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738507) (lf 8634040113371674230868) (lf 14832738507) (lf 14832738507)) (node (lf 9224444023324234301610) (lf 1130514570298343492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190509573) (lf 131948912050187) (lf 8560262128882793775160) (lf 46731190509573)) (node (lf 3959873587) (lf 7822338320538517733428) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1103475376321282056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9224480056518695862450) (lf 7231952413996934955016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 1008892084880998428) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648939) (lf 954865381221597242) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 1103503964429336596) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 8560081960708442816524) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 128655343566906) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1080983764853276736) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229092) (lf 1130511269750145062) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522871) (lf 7010591495007622332442) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 7010591498306157215776) (lf 1597573)) (node (lf 125906229502117) (lf 15435874376) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 1117024657037197376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008828350631) (lf 1130525563669954602) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 3416479) (lf 8191327237512327004198) (lf 647185)) (node (lf 6936768500368374268044) (lf 918828887084433452) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101173905) (lf 1035945570495938646) (lf 15101173905) (lf 15101173905)) (node (lf 69826572574799) (lf 1103503968053215306) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7822230220957683957892) (lf 10469507100) (lf 8560262135479863541828) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1035926878798266420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 2039929) (lf 5682263784414951669772) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1035913684658733084) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244527) (lf 963872583295090746) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373654) (lf 1130531060154433562) (lf 123160269373654) (lf 123160269373654)) (node (lf 3162395) (lf 7231817312605183361044) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 8781623044573571514400) (lf 2483200005)) (node (lf 127005875364007) (lf 119861129461846) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745221) (lf 1117012562409111624) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642341) (lf 1103509463866605616) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 1138760) (lf 7969822198936891752496) (lf 1140957193)) (node (lf 7449600047) (lf 9150611975841031946284) (lf 7449600047) (lf 7449600047)) (node (lf 14698602707) (lf 9150612004428334268512) (lf 14698602707) (lf 14698602707)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 1515681) (lf 7822230220953321111580) (lf 1515681) (lf 1515681)) (node (lf 12819292339) (lf 100060390490166) (lf 12819292339) (lf 12819292339)) (node (lf 16711950553) (lf 1130511268005314572) (lf 16711950553) (lf 16711950553)) (node (lf 2007277) (lf 6051225687487578062860) (lf 2007277) (lf 2007277))) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 105015844126878) (lf 117653516124224) (lf 105015844126878) (lf 105015844126878)) (node (lf 1859683) (lf 1103509462792863776) (lf 1859683) (lf 1859683)) (node (lf 3227941) (lf 7969786154746709934100) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3211615) (lf 8781478931584518651940) (lf 1122313)) (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314784459) (lf 954875279644983372) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630363545429098570) (lf 1130511271360757822) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 102258876825607) (lf 8781505964177399201848) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 954862082686713908) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237829) (lf 1080992561886003306) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007251) (lf 6493992579054663139336) (lf 2007251) (lf 2007251))) (node (node (lf 50029859676187) (lf 918820090991345692) (lf 50029859676187) (lf 50029859676187)) (node (lf 16711622839) (lf 963870384271835190) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 1103472078591655956) (lf 120410684874907) (lf 120410684874907)) (node (lf 991329) (lf 7231862344203410636812) (lf 991329) (lf 991329))) (node (node (lf 10625756950164884652048) (lf 117659958689846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 1053958868151468096) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 1103500666968145956) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244337) (lf 7231844337501482516506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1155085) (lf 3457387) (lf 6789167522324991524902) (lf 1155085)) (node (lf 1351106279510458404) (lf 6863008545114027376684) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 8634085149367948017748) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 1130525565414785092) (lf 15906726117) (lf 15906726117))) (node (node (lf 10182981059645553156100) (lf 116553870278663) (lf 7969876249829001691198) (lf 10182981059645553156100)) (node (lf 12148170899) (lf 8412670159695316156468) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 1103483072902791176) (lf 14564384967) (lf 14564384967)) (node (lf 2007221) (lf 8560117987306438590472) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539944263818) (lf 9150503880653881835548) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015911211163) (lf 1026922976333267002) (lf 105015911211163) (lf 105015911211163)) (node (lf 8265136760400524181660) (lf 1103512760522489876) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293449) (lf 7969822179145682452492) (lf 3293449) (lf 3293449))) (node (node (lf 15235063971) (lf 589888) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1035951066443415616) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 8191183115727181119514) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 7969885237237047148570) (lf 548869)) (node (lf 15235113123) (lf 15301640256) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 1053967664244621376) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 1130534359494672422) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81000834017453136398098442) (lf 3309935) (lf 7305739406784581795878) (lf 81000834017453136398098442)) (node (lf 130304007577771) (lf 8043618180232095678508) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832738445) (lf 1053958869493825620) (lf 14832738445) (lf 14832738445)) (node (lf 16175177901) (lf 1130514570432561222) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 1053962168901124186) (lf 8560181067388035842110) (lf 117108525670547)) (node (lf 12550824083) (lf 8265105214304626065460) (lf 12550824083) (lf 12550824083)) (node (lf 14967038151) (lf 1103490769484300296) (lf 14967038151) (lf 14967038151)) (node (lf 8523800631) (lf 8191210127429340741640) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 963856090620674076) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 102263037624378) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1130494776270176282) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260685) (lf 7969849200743446724620) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3244363) (lf 8191183119025716002848) (lf 1597587)) (node (lf 1026915284114751620) (lf 116561923440716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14362927298) (lf 963886874261880904) (lf 14362927298) (lf 14362927298)) (node (lf 9076870068535266394310) (lf 1130504673351368752) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 10470121500) (lf 8560081977201117233194) (lf 647199)) (node (lf 8707709976289488437388) (lf 8412634126500250615852) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16107798672) (lf 9150593986731289870426) (lf 16107798672) (lf 16107798672)) (node (lf 110621361578709332299202606) (lf 1130534361910591562) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1761439) (lf 136349911810076) (lf 8191327257303536304202) (lf 1761439)) (node (lf 1499191) (lf 837769590544482358) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495457864) (lf 1103472078054785036) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1121531563521933528) (lf 6493920523659648335884) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6936696433977169445004) (lf 98967589650476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 34638576148511) (lf 1008908579568877626) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7010483405318030360596) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3408215) (lf 8560054952304818077732) (lf 11074084997)) (node (lf 1035927981531652258) (lf 14362329174) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1053967664244621384) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 1103489673193881656) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 7969849220534656024624) (lf 3288604689)) (node (lf 11745452199) (lf 1080958477025542188) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 1080987064327864416) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194289) (lf 7969624018563054534664) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805747849) (lf 7896026204447548293148) (lf 10805747849) (lf 10805747849)) (node (lf 16577388711) (lf 1026920777310011446) (lf 16577388711) (lf 16577388711)) (node (lf 1558297154224275482) (lf 1103500665357533196) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1810621) (lf 7305604284502109274124) (lf 1810621) (lf 1810621))) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 136347495497792) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 1103475378200330276) (lf 15772459235) (lf 15772459235)) (node (lf 3309863) (lf 7231979442191768993812) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188989885118226438) (lf 3375461) (lf 7969876235535350530084) (lf 1188989885118226438)) (node (lf 129205167022243) (lf 136354877866086) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053962173196812426) (lf 8634103159368411021388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 130307900137643) (lf 1130525565012131902) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161191059) (lf 1053944576715079738) (lf 7969885253729721565240) (lf 14161191059)) (node (lf 131953275027628) (lf 1080962874132135988) (lf 131953275027628) (lf 131953275027628)) (node (lf 9002984002601856041108) (lf 1103463281693196296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023603) (lf 7969759126551875895304) (lf 2023603) (lf 2023603))) (node (node (lf 85232590831888008332066826) (lf 1053928081825726492) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 1035927978309894198) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956382669815962) (lf 1103486372243030036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 7453232280287582666764) (lf 3187075) (lf 3187075))) (node (node (lf 10805813393) (lf 136351656640566) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 1008923970718318656) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 1130534359360454692) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424565) (lf 6789140494130157486106) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 7969732118148251156512) (lf 286739)) (node (lf 55528894275589) (lf 16643981376) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026932878448541828) (lf 1053968763756265536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777095) (lf 1130507971483648042) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 8560118003799113007142) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 954857684640202796) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 9150566962934502342742) (lf 5302214727) (lf 5302214727)) (node (lf 8855504637150434525356) (lf 1130525565549002822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295474325) (lf 1117015862219309152) (lf 8560262132181328658494) (lf 14295474325)) (node (lf 1387139475112869924) (lf 9150566944242804670516) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1777753) (lf 1130522262853320712) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7969876220142187741192) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305635340) (lf 981870489130188828) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107357) (lf 1035930175722291258) (lf 12685107357) (lf 12685107357)) (node (lf 105785658228184424664121374) (lf 1103489671180615706) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244303) (lf 8191237151226128269324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375437) (lf 7305766425083811184672) (lf 872488965)) (node (lf 10846928735012479320070) (lf 117661971955796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200121538) (lf 116556688949320) (lf 126458200121538) (lf 126458200121538)) (node (lf 9076870068535266164902) (lf 1103490772168654896) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 85771235622940) (lf 8560145027595900534826) (lf 1302673)) (node (lf 4228259887) (lf 954857687458938924) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8855473103149164445786) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1103512765085892696) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429905055) (lf 774704902646890524) (lf 14429905055) (lf 14429905055)) (node (lf 11437512781245968695334) (lf 8043618185729653817398) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14564384981) (lf 1130496974353940492) (lf 14564384981) (lf 14564384981)) (node (lf 1121530463204868280) (lf 7305577262904345001996) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8117414155484147122316) (lf 116559775957036) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96114251527134608856825886) (lf 1035930177333149754) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321437) (lf 1130507970812559392) (lf 15101321437) (lf 15101321437)) (node (lf 3522845) (lf 7010501419716539875348) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 14630764634) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 1080990361923141704) (lf 58829979607107) (lf 58829979607107)) (node (lf 1117024664621465828) (lf 1103500668310323256) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1187981) (lf 98965375156276) (lf 7969885249331675054128) (lf 1187981)) (node (lf 16040452263) (lf 8043600170231632674868) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1080989263351119972) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587504) (lf 7969660047360073564168) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14563844233) (lf 837755297430192156) (lf 14563844233) (lf 14563844233)) (node (lf 66524279136309) (lf 1116992771199598646) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610379350171) (lf 1130531059214909452) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523604031) (lf 6789122472035066576908) (lf 8523604031) (lf 8523604031))) (node (node (lf 1564831) (lf 126455917625396) (lf 1564831) (lf 1564831)) (node (lf 4362543137) (lf 1026932871938015296) (lf 4362543137) (lf 4362543137)) (node (lf 15504007363) (lf 1103483074781839396) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 7305793440084505690132) (lf 3244331) (lf 3244331)))) (node (node (node (lf 221195) (lf 3506533) (lf 8560181053094384680996) (lf 221195)) (node (lf 8633913990596238000266) (lf 15704506474) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495237412451287052) (lf 1053954471447314508) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 129207851638955) (lf 1103490773510832196) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013756563) (lf 116557561364544) (lf 7969903268128231079992) (lf 12013756563)) (node (lf 1466419) (lf 963869282075738164) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1130491476527284232) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 7969786148149640167432) (lf 1859795) (lf 1859795))) (node (node (lf 102814874558611) (lf 954848888547246108) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559987) (lf 1116992771602710582) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853149) (lf 1130512368053829652) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8560054939110678544396) (lf 3260675) (lf 3260675))) (node (node (lf 1335331) (lf 119859250413626) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 117656200593472) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1130504672680280102) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 7010528444612839030810) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7969759139746015428640) (lf 1138821)) (node (lf 125905692565667) (lf 14362001480) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1080992560946430016) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1130512369530224682) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7969849215037097885734) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 1080958476085624876) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 9150593984532266614870) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 1130534361642156102) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 94568469331996) (lf 7969885260326791331908) (lf 99516339626117)) (node (lf 101716973740197) (lf 9150593965840568942644) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 1130531058946473992) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 7969903241739952013320) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638235) (lf 8855464061865049227292) (lf 103914654638235) (lf 103914654638235)) (node (lf 851282596235411612) (lf 918836587021303866) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 123710025195679) (lf 1130522264061280282) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178773) (lf 6051225691885624573972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 7969885240535582031904) (lf 1409392645)) (node (lf 100617059360931) (lf 126458065109076) (lf 100617059360931) (lf 100617059360931)) (node (lf 57730333745223) (lf 1117010363385823304) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1130522265537675312) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433759) (lf 12483387450) (lf 8560262121186212380714) (lf 1433759)) (node (lf 7449468971) (lf 9150593961442522431532) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 1080983765792981082) (lf 14698586323) (lf 14698586323)) (node (lf 131957436268718) (lf 1130534363252768862) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1515669) (lf 8855211860285916020764) (lf 1515669) (lf 1515669)) (node (lf 12819308727) (lf 8633913996089433210934) (lf 12819308727) (lf 12819308727)) (node (lf 136904298930389) (lf 1103486371706159116) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 8559955859918876213260) (lf 2056429) (lf 2056429))) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 1116994970625966138) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304993) (lf 1130514567882424352) (lf 15101304993) (lf 15101304993)) (node (lf 3277089) (lf 6789149498030877360148) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3490139) (lf 7969822192339821985828) (lf 73735)) (node (lf 96218878664867) (lf 15033417824) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291233317385788735498) (lf 131949851967560) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880548) (lf 1130531062167699512) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11879587985) (lf 954863185889493046) (lf 7305766438277950718008) (lf 11879587985)) (node (lf 62126769446957) (lf 8264979113515059462196) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522401300) (lf 1080990362862747750) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023669) (lf 7969687068957837836296) (lf 2023669) (lf 2023669))) (node (node (lf 14564139145) (lf 8855274910680699322396) (lf 14564139145) (lf 14564139145)) (node (lf 1405189058732695606) (lf 918834387998048310) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 122610245066955) (lf 1130488178797658132) (lf 122610245066955) (lf 122610245066955)) (node (lf 1040481) (lf 7969714092754625363980) (lf 1040481) (lf 1040481))) (node (node (lf 35736342749213) (lf 102266795671606) (lf 35736342749213) (lf 35736342749213)) (node (lf 5033730115) (lf 963886874261880896) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 1103490771363348516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522861) (lf 6051252716781923729434) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1269899) (lf 3342697) (lf 8191327236412815376420) (lf 1269899)) (node (lf 26941055131661) (lf 810742495222071340) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480331) (lf 8855401042256591503444) (lf 15906480331) (lf 15906480331)) (node (lf 9224435015574619766954) (lf 1103500669115629636) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 46732801187861) (lf 136348770959424) (lf 8560289150480558047288) (lf 46732801187861)) (node (lf 12282405043) (lf 918833288486420532) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 1130496974085505032) (lf 119311441748167) (lf 119311441748167)) (node (lf 2040053) (lf 7305739390291907379208) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 1053928081825792028) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 963872580610555962) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 1130525562193559572) (lf 14832804045) (lf 14832804045)) (node (lf 3211529) (lf 7010591487311040937996) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1117012562409111616) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003056068993060733092) (lf 1103490771497566246) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277113) (lf 7231952423892539605018) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 7231952427191074488352) (lf 1204363)) (node (lf 125905692565637) (lf 15704342600) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821732469624815622) (lf 131949851967552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941383) (lf 1103509463463952426) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 3383707) (lf 8560262118987189125158) (lf 253963)) (node (lf 8707709976289488486564) (lf 1026915279751938092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16174915729) (lf 9150639020528540401750) (lf 16174915729) (lf 16174915729)) (node (lf 69826438324327) (lf 1130525565817438282) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302675) (lf 10469572636) (lf 7969903275824812474438) (lf 1302675)) (node (lf 9002857885867424759956) (lf 9150639001836842729524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526963769429) (lf 1103466580496564236) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121032793) (lf 5903624713299868942348) (lf 8121032793) (lf 8121032793))) (node (node (lf 88521223348365) (lf 9150638988642703196188) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356244511) (lf 8486484160886587736122) (lf 35738356244511) (lf 35738356244511)) (node (lf 1008928926708973726) (lf 1130534358689366042) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3195163) (lf 7305604288900155785236) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 6789149506826970382372) (lf 4630683653)) (node (lf 100067236438178) (lf 123159664394326) (lf 100067236438178) (lf 100067236438178)) (node (lf 48933166948361) (lf 119855223881800) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227529) (lf 1130531061630828592) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 16644137080) (lf 8560118009296671146032) (lf 2214731789)) (node (lf 11879702699) (lf 1026915281496997932) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 1026943868799320160) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913457) (lf 5682227753418909384712) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1777825) (lf 8264952078723155656732) (lf 1777825) (lf 1777825)) (node (lf 12282388647) (lf 954863182198341686) (lf 12282388647) (lf 12282388647)) (node (lf 1117015867454570708) (lf 1103490769752735756) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2007261) (lf 6125012663782550487052) (lf 2007261) (lf 2007261))) (node (node (lf 6375858207) (lf 11543756844) (lf 6375858207) (lf 6375858207)) (node (lf 105015575691422) (lf 119852807815232) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130531060557086752) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7231952420594004721684) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3277151) (lf 7231979450987862016036) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 136354743648356) (lf 129204227498147) (lf 129204227498147)) (node (lf 981896882577490058) (lf 8412724216084984234060) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1630363545428901930) (lf 1130512370872401982) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 102263910039610) (lf 7305793459875714990136) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 981883680853590068) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 1117021358905032810) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007219) (lf 8191093033839028895752) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442067) (lf 954848888547180572) (lf 50029725442067) (lf 50029725442067)) (node (lf 16711622837) (lf 9150566945342316298294) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675210) (lf 1103478675661520916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 991297) (lf 7969732107153134878732) (lf 991297) (lf 991297))) (node (node (lf 87046201075363972919820304) (lf 123157516910646) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1080980466318344256) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 1103503965503078436) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3260721) (lf 7305631313796454940698) (lf 3260721) (lf 3260721)))) (node (node (node (lf 42334217805837) (lf 3506539) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 1351104630041640972) (lf 819749694476828716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849485) (lf 9150593983432754987092) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726093) (lf 1103509465208782916) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312403) (lf 1053958868151468043) (lf 8560172060188781084734) (lf 10537312403)) (node (lf 12550856883) (lf 8634031088580233429044) (lf 12550856883) (lf 12550856883)) (node (lf 122609976631495) (lf 1130504670667014152) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 8781478916191355863048) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 918820094346887196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 1035930175722225722) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560117989505461846028) (lf 3326217) (lf 3326217))) (node (node (lf 11476983971) (lf 14227767360) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1053965465221333056) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 1130525563401519142) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 8560117997202043240474) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p41084 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2932c78324c7226c3ed52618e66453292fc07b017149763988c1f182e1a7c608525b8e62282c50886951419496644a878ea4af01a467d52558f260b74929c7710fc14946003841ca49f01bc0388d88a49b017c8f3c0ab23ce1dd23d1c8850f45492e1a083c0a4930d041dd52418e6a09344fd869f13e548fe39889b9137e1a7c4db51f78e6a0ee41a0822ca3a31cd419a83b8845b48fc116873b0e6e1cd48e881b323ee3704916829f246f0b241de51d19c0e1cd48e88e41058649241de822d246e0a1471182b300e2016439a81d31d6e4784055878f0eda1f0c9205249a46e4744720922d1b82030c68c92458086453a8e8d23f1bce381c0f8923700ea08b439d87370e6a1cc416a829f059209c401292111b3e01bc8e89243018e48646e051d1859248dc03a91d123c202e40e98eb6a4870ab402c873501561e3c3b683b90f860c9c117523f839e48fa920d1f3064e0ee291fc735243e381c920923f1b81490691b822d052639049208d19018a0a2c7118e0703ea0aac39a83b91c0e0164193822f248a483e90787bea48304ec92081832436367c6e08185026a35fa920d23707760c9c9218d1900ae08b41498e410516388c15592410ece1efc8f983411c0d490691b822d052639049218d19018a49046e087752489491e018805ea48b015c099805f006235fa921d237009a474a920d237045a0a4c720828b1c460aac8fb80c724260b3470381f507760c9c91483371cb148fe39a83b9246e08b41498e410516388c0fa8059018e0aac1398327045e1efc3b383370fb2396491ec3cd05b148ee44c87bea473226c3cf5237845a47fc1619214a46b073c1de51ff8e761cdc39a873105460a9c03c82c91051474639a91d0a39f0a9c414c1f904e108b68fd8e2323fe473c9168e4104ee354c06591fb1c46473c9168e4123fe09dc6a9807504ea379c026808f032a367c0c191ff23f6388c8e7922d1c8209dc6a9807504ea379c026808f01261ccc41484791d4e150c116523391322052414ce4104ee354c41484791d4d48c6055879f245f226c3c648299c8209dc6a9819f1afe037c03884690e6645342428eb71d0a47840de8828a45b0714915c73524470b0c1de51cf839e473a414c3d702ce11443d18885105147e63d881dca39f370439a91cf0306486c6cf83bd016247928e7c735239e47ec71191f907760d0470382b303ea0c9c6e091f71cb2488c914921305863902914c059079a08bc0ed87bf11321ec2913c1db244b02ac8f387b0a447370439d8739017e030c6a98d1900ea010c8f7808f244304d40d5521f859a0ef290ec04300d1486e39a873302fb01dc0be51e5a3ca061c03a8d52a4331cd490bc1c5077948560e792138e6a0ef2908c1cb2389483e44c8774a41b1ecc905c89b0f31482636682e8a40f11a42285205913e22328fdc7350e6201e48fd520388f2118a186c07b08cd00f6186803d042148063b887c6a3ff26fc3ac89aaa3fb1f1c05587710f2547be39a873323dd47ee164826c845b453475b4225844a006c11651f98e6a0cdc1dc51f783661cd439981b51b3e47d603b91eea3e707d411751f182520ee28f7c0e9030147b616c91eb815647a63ec91e791321e2a8f2c183030a061c6bf8d5323c7012c04751e18e661cc424a849123bf3a5c8c38ea6a3bb47344de51dba3ae379a8e5d1cb00d1476616691d783ee08fa8eac1f70481474e39a806923a302bc8e7c0b1077947363a9875f1535472e39b86e90db2011c02485f8a39300740148222a38f01248a751c58e6a1ccc3fac07703010eee39a83b9877602dc1dc47738ee61fd28d9d1b30ff1470e37d852d0e55080e10082030de947060b0818c8fcb22743f251bd8dfa46f28dfc0d903d913c6384841909e146f617b831ea37745cc01551b9871e04348db47ef913e1fba8dbc6f705f20d7c18f51b58df612d42978579021e13928d9c89f0fc546c625884d2a35f128405c489191221b528d6c7a9107b225c41e51ab863e014411351a990ae21943ff51a79072214644f8850a34b1bdc3258726a347035c17251a189e220e4422c89f1089467e39a8383070a0c14135519d8f521f9e44b87e6a337009401385d6a333081c165826aa32f0b2413451958a26464e25784d0a3230064013840c9f1b3e3413d90cca31f07ec0fc917ea31b0e0c8bf807903f20b24135518b83f20a24134518987c6117a8c3c07b07c6119a8c2c2db23071efc8c0c8990fb10e1e39a838d070d45fe39a8386a2fb0744283859e90072264401517b88521c542135179885245de30586130de945d61c582f9063945ce0fd81fd0de945c6388859ca2df071c2cf516d8e1e1cb218cc02707be0f8408e83190de945ae2a0914d22a5216e44c885aa2d32a6c1c68b86a2cf2a641c68b848e5f1bdc39751658b6612aa8b1c7310e6a2eca8b0c6570ca21c3c395515f81a601a210ac101042a00aa8aec2c50d71117e03d845ea2b716dc3a451598b5e1d228abc4ab22ab02bc2d051539a16150c689514b80f60f748a5515187b610a28a7c0d500d145360e385b30b41452e239845ea293088410c802aa28f1a3437586dd228b15ec8a1c3950e9145062bd8748a27f0b2c136513d83fe09a2434c89d10d144ee225854aa273188c898513781e205ea89ac2cf047d44ce25c84bb005544c60ff82c7048d44be2c084b30a89) (ReplayFast.packedGroup 6 0x2214403878f112a1f0c40c878b11321e040e181cf01661ccc398938f230e118c233846907a60f74901939d27464e846a0818725a14e8e0378df51a5600d40c38082a743015c9cfc60524fd4e7602b8da51b6a36cc9cdc60526994e3e0d987330e624e4c9cc938f1cc14e663a8836507960eba9c9c7330e621cd49c98daea72f196c5d053958386073c0e891ef016e1ccc39887350186031405e8d811b5e36ec6e08dab1a4a4cc49018da7272736dc9c8c3650cb6150c5d051fda3fa08c29c7c5432553196c954538d8e661cc4249849726814e1e05b87310d761adc2fe86bd270e08ca9c5c65b1c1d303e15d8057018a02ac3c5878f113222543ec87c305be08c435e86930bfa303a9c4c2ad016e1cc435d86b70bfa1af41189387a3060b7a9c2c2711b4d22760e381d31b5d223e44e888f0da94e0e1d089d6a70309cc1274b2f8e661cd4597839b07462e8a9bfc7330e6a2d0c5fc83a916f14df62a18bf8a6f702dc9bcc73126014dde02b803300bd4dd61b283aca6e74b243ee4b4b816e02cc398873503de07d45a55371890a12929b6c02f26d94dbe2fe86baa6db061c040536b9c464c946f353698d7639029b3d2031c314d969808e08a6c70ad41558e28a6c31d940ee535f816e1cc424784931d1e3adc9aec6230d754d6e32d8e9ea6b31b1c6f5535780ae4ba2961c7330e624b0a9aac2bd1c454d4e99387370d7a1b3c3118e171c6236d472f82b5018a4d461e382dea69f02dc8eb51db864e02dc8ed534d886a10729a5c5fd04814d2605780b70ea21a9c35e82eaa68f02dc39886110d754d1624c91e0a4b349641194b2f8e661cd45b083a1165d4d0e3668eb4a68336dc8c38db4a67f22144034da39b4e4c946d1533d815e02dc988522f84e60b9259bcb371701373600a80ab245e1da23e8c8610fa120a639887351b9a382403c8828a6774cec6cf532583f24c9299dc3651c454ce62338e32a66f07e41515335857e37a240fc80b103d4cce36282eaa66301d43988735050a09b2997c8610f494a5e94b80aaa65b07e4111532b8f1a02aa994ce0906ca38a2993c079260d4c96398873500f20a041375323a596076a990c057017a0204030931fa5921e1298ec365049d4c6e2c08cbea63301c41275303a60602aa98bd1c501c606c2562c2c105c92a56562875915294c5639d87370e621cd415382a526270afc1384ae596421d6457253078e621cd49835235858648d23c4c7d110c21e22988c6cd05d54c3e066829305c94c3630b842ca6171d5460d52a580ea033414992a4a6130e848d9530783fe0b1c1385305858208fa912d22503bd4c0e4428790a6031b1c35b52ff8582475a97ec76519894bde39892f714dd4bee3c980aaa5f347bc6c652f78eb2282a41dc89d10754606179831096d70bcc1b44b4b84e2383a59bc7310e6a2d2c59b91628f971f2c8c082d896971cc45a5839b0752306a5a5c73116d60e845a552f58ec6337259bc3a3166d4bce12a87cf0f9a225444d87c30fb647cc93f83a30bfa4bc616f86bd0d654bbe179830ea5db4af473052eb9cc2124c73652e9888200d403152e78ebe337a8f7c1c923dd4b9617a83a906d14b7e2428092a42b1cc416886c30d6d1e663cc889b0eed26ee90a91f7249226fc4dd92dea5c7362432d8d94a2a7454c67552e182c6162c6cc52df8ea626f2961c49509224b0a96ec0c925254b6e0719210a3c702bc05991e29ab7356c96d8d1d030a348296dc18b030e355a6adcd5b1b020624692521585a248528d9c2f323654b6612892d7815648bc3e652b591321f2a6e4cdc9256a34ba96ac49709264af49228d44a5a71ccc3988e19230e385a921c1f524854b46399873108c64af4234802f01054b3e0fa860504694b3602c91f30466181470b523f912a1f0a4ddc7310dd21b844df923f137218a432586951375372613d82771b914b2e3da92c9912a1de2963c7330e62342c8c38d08a48f016492352c58e661cc42498497258737ec8c38df8a3670c3c8d983688ff3227c3fc52c18c02181474952bf818a03049018ce4a57b1ccc398807b230e118c23c8d40a577031c0628ceea4bb30643a98c1a981f1cc4607925d0d32306a95cc15319ed4ade3e6926305b54ad613a8d28a56737ec3028e86a5634994042478391361e0a8f5d1eb05b54abe9018d2aa55b1ccc3988d871b2a18148c38d92a557350493c8d4aa40b1b549028866a5531d2c65a52a7819e4a96026808e8edb01cc9528059039e49e470e8735037a02ac3c7876d07721f0c1938232a54b031c0628da7254704ec67b52a191361f3292cd2590f854a7e02c927ea53b1a54658529b9bf6342c93f80c523094a660da81870156020c94bc78b11321e0294ac0c104f60b6a949c0750086023a948c7350e622ebc34a8baaa51f1cec39c813b24414a3639d8739008601140d747718926125c74347678f7e1f1c3b387710eea2074928528b8eda4a263c780aaa50f02ac3c5878f0ece1db43ba881924a349440315285912a2062941c7c710c22072940c05900b637e293fc1f5046149f6718927b8c0a0f64211520380ea1ccc3989202a4f31ccc93a5277804a09c293ac5070b4949ce39987310926125c938ce33230e38c2937c65b07b2150c22b51ef80ee47ba936d1871d1d49ae6c991871b2927de535824d13ed49a6023914ea4ab49540555267808e)) (q (ReplayFast.packedGroup 6 0x17c21d8e71005a4b7c6a053419052374c99392c383a238723f0c737105202dc39886bb0c46374c35e91ef264e493c0d980570e764b0c15192030fc2387470b8e1903a6123c8e891ea8fc31cdc414873b264e4b0c1519203016e1cc435d86231ba61af48f7924f0366015c155934f03a61f849a083c71b2636542479254a69f20a405b87310d76188c8f79327249e06cc02b8e8f1d3e123c8f5534185561cdc41493470e764c9c96182a3240602dc39886bb0c461af48f7924f0366015c39987350fc20f1c1b2925505ba2de45c087dd0fb6113444a889b1d463a1c3bc87cd0876093c0028062a58720a435e9327137647443f083c713551f8641480b70e621aec311934700ae39ac72f843b05b61f8403388610ef946ae1e383651505374e0ea8829264e47bc05b873b0e721ccc39b87311ba61264248849524d6478496986bb268e188c7438e932406452c95e81ad054639c40c38277088224ba6e9c6bd1ba51b6639d86d90dda07dc120823f0c8e0ce48d582249ba747bc4149327249e06cc02b81cf23a202ac6e9878b11321f649a882df079a4b0c72251d1a6c60abc7074dd3815647ac3c588990fb24d4470782751ba5395e9938e21055602ac3c588990fb24d4416f8e6b079a474472b52c386724d3a414d1ef036602dc02b873103a2073c0e188290d6e1af49ac93411b0e36946f88dff258601bc06180ab0f1622643ec937d26a237aa9bec731016e4c044145341816e1cc441481c303a202cc02b873526fa4d046dd80c326f638ec1e3938903de07d41388e1ca6834d6405b873110521aec2fe81c323de06cc05980570e661cd49a08d81018649ac9c28271005207bc23391fd00e636529c2d24f1b1207d48fe526b8e661cc4248849524d54d069ac80b70e6220a435d85fd0d6e070c0d980570e6601bc9ca9385274247f4248849526814e8606286c71b554e1605b80b30e621cd40f781f527094e56037937d26b202dc39888290d7617f435b81b30166015c39986e90dc21cd406193950c6618b420b9187274207bc00281f504e24b4c248924ca7431af48fe823109221efc44c86c70fb24d447195395818601bc9be93590e6202dc41486b70d7a06cc02b937b27424e548f4c0ab078e47a416f53a1816e1cc435d80b30e6a124424a939d078e4e240f781f504e24b4a9cece3f0c1e38c29cac731016e20a435b937b0d8638fa9bed359016e1cc441486bb0bfa070c0e781d10366015c97c8daf1696399c03780c323fa4db639987310922125473091871cbd4d6639880b710521adc0e7935905720ab43638e28a6b31cc405b88290d6e073c6f882af26b120a60e78829269b4d3415d82bd1be14d3670382b91cd920a69ca81c3039e07448f781b3016e02cc02b87310e6a20a47038d9f1b8239b475b91e100de02ac3c588990eea4d34711827103f24ddc6f3534da3de367c03781b300ae4784055878d11361f343cf80af01661ccc398836503ea093c13991e502ca05a400185431d4e118c23492991a53480c6a94829a72a073c0e891ef0e661cc44148dff1cce36646948e1d06ca4d34249849724db49b474f534d9a5238740fa91ef1b3201bc0d980b300ae1ccc39880ab0f1a1e3c44d88950f9a206412a865b1d3e461c2338e8f07a60f743028da3a69a39f2694d1ef1b3201bc0d980b70166015c39987310e6a09c401481ef08ce3a7c24991fd0bfa18142148e8e90534e540e181cf0366015c39984991a52368c9b6806f01561e3c44a8819274220a46d28df11bf637ac3a8937c981f0f1c5fc4829981e073c0e180b701661ccc398873503de07c45a5827110521d446d38e1926fb0f1c9be4c0f893206cc02b806f01561e44442885f0f1e22543e1878b11321f640e781c323fa08bc3028327274a1d449ce8c0f1b6e150c59753a58bfa12640d980b701661cc439a8e611cbe383c714854304e209b40148273085e0b6c27686990b254e763a88c0f078e4e745974c0f80de12643998bf9181e4e762a18e32a6db073c0e1849923de06cc05b80b30e621cd46c38d8d1b02362c6c48751078e09c447c81ef181d368e0e781c31a5212648f781b300e24e746c38d8d1b02362c0fa83c7181d34a624c939523de06cc05980570e661cc469492f71b0e368c9278d8925c602ac32d918708ce1e3c9568d9307a60f7444a8d9110324d326d1d1ef036602dc05980570e621cd41389331005207bc690806d23fa17f430284291b2534a624c9395038606cc02b806f01561e2c44c8775273a34a49bb8da29a5312649ca81b300ae01bc055878f112a20649ce93a10f22221442f878b11321dd43c081cf016e02cc3988735274a4eb43a88d290a863864136933104e64db46a253ad80de02dc05987310e6a383c136933104e64db469c4d29a72a070c0d980af0dd21b842c9858f09da169c6948e17275710b425586cd0c5134a68f780b70e761ce43999331264a06b44c7818726ee34a29d2c499272a06cc02b806f01561e3c44a8819273a4e843c8888510be073c37486e1082e18c49d28df11bf64ea63a885430b56163a9d2c4990366015c03780ab0f1e22543e180b701661cc439a8605274a4e9e13881ef04614e963998e0f1c321d442a18cb0a74302dc05980570e661cc439a844708ce00a41e983dd04e2384c6f4939b25a54e7624c93950366015c03780ab0f22) (q (ReplayFast.packedGroup 6 0x35de0e88d76a6bb4c9c70b8da324b549be93782b5056e397c6d18e6ca4df4c9c7078e171b4636ca92dd2d30926388a8f1cdb324dd35be0c18db5030a061c6b78d41254a478c92d8dd8a673061c95e4d7790521a5c69e9355264e374c8f7924f0366015c0e7934706ca0ad40558d770f1a226c3cf87cd02ca003c99c5355816e1ccc3989379268a3a3c9af86d89aef060c41493271a7a374c0e79347056a0d948f7924f0366015c399873101561e343c8889b110a1f3440389f726aa3a3c75b8dbb230e06140c38e9f1aee352c32d91e304e6094a9aad347056a0d9439987310a86477c3a883af26aa36d48c39392a6ab1ce439a8185078a07645d385bb028a04e46b251df8e661cc48ef53478e661cc472f8e67230e150c7304dd3a5a6150c70e4d3da3de20a4993924f0366015c4fb8dd31a7a367c6c49347056e02aa937ce0f056e39b269ecd3d1ba627dc8f78829264e493c0d98057039e37847078e6d056e02ac3c6889b104a4d549378e60a6ab47bc4149327249e374c0d980571a7a27dc7368e0f056e02ac05b80b30e661cc423391e107ba39729a5c75107614d1e6e989f7105247bc05b80b30e661cc496f846723c20f746c8534188d2118a92dc1f3270134f68f78829264e493c6e981b300ae27dc6d980ab0f22221442f8d3d25be4d047118e190386496c6d3534193ee34f496f91ef10524c9c9278dd30366015c6d980ab0f1a226c3e6836526824ce6127827326714d064fb8829082e1a5c05780b703de1ba437082412622189a99cc69725db02bc05b82e4a5bf20a499391ef25874bdc9718d9ea50f196c22b525b83a24ea470e498f8e661d442a1898e9b670ad49aa4d3d9ba627dc8f78829264e493c0d980b70166015c399873108c6119c239920308d234f47118e13057a47840554d3d9ba647bc4149327249e06cc05b8057056a02ac8f08d911a7a00bc94c81c31b6547863c7889510320f4c0148057086a4d2c20e51db9b22395e01a843500c1374e4fb8497092a074475b49f7a6f61a5a44ec89d1cce07146dd46978d2e27dc0e78e2893ef20a499386971c1247bc6c580b70e761ce439a836513ee49cc72093471b4638fc718843b092a123c71d8e33038e480c6d581ad1a66253e0c3894e93ef20a499386971c1247bc6c58365016e1ccc398873513ee38c48c38e331b4639046dfc65b0e9a2eca6d1c73126b9113e15a83650022004c0b5844f04a927de8f78829264e493c34b8e09056a06cc02b80ab0f1e225440c80b30e661cc44fb8e3f0876368c20e83d307b24ce26d1c0b70e6217f42ff936893ef1e44442880723de1a5c6c58829036602dc05993471c8227dc0e88e3a93ef4c9c70482b506ca1ccc39887350ea22e8c1d88543064e38cc23387e1805208fa34bc1c30d2d1a7621d89368d2f1f841578731016e1a7439b8829268e1aec31185fd0d2e47bc993924f03661cec39a8d811b4e36fc6da8365087624dc2478db724060a8c6928277150924de02b92868fc31a5c0e181cf1b5d1a7634b882924921a744fb8829264e49248e8869723de493c0d980570e621cd46d187e10156070c3c78d811b4e22541b28b871702206432d89368fc3124c3f04da3a3de20a4993924f0366015c6e08e232676071c75b91e101561e2c3c88899110a1f6440383ad23b609d416c49f790521a5c92483c90d3924de3f080b300ae1ccc39887510d3e24dc0e38db7230e119c6da83d307ba107421a8db2926f02cc02b87330e623a7c8c384671d1e0f4c1ee8da28fc31ccc398938d0932125c0e3926c8db3461c74f469d838636ba34bc829264e02dc059873b0e661cdc39886d90d6e49243f089370d2e0f1c1e68e6d1c1e391434e802903ee119c14f8e610cb626e234ec829016e0ce411f46978db220a439880b70d6e492439d87e1126e4c9c8e891ef249e06cc02b87330e6e1cd434e86971b3e388c99d91ab16f22e0415191ed089a480c7534697a3de20a4993924f0366015c34b469da3de20a4993924f0366015c7368697a3da1cc434b869d183524de39880b70d6e0b5c49b925b1cd924de16b873513d60b5c39880b70d6e47bc414932724b64cea3f0c8290e6202dc36c86b724924c9c39a87e1126e307c5c18c17049a388c7078751258524de99387310e6a0f1c4fb8e0e8fc320a49938731016e1b6435b924923a21cec0ea91ef0366015c39c87371ba60f1c3f08d8d00fa061c0d682a3126d374e92787310e6a495460f8b83182e1a8499d8e6c8fc30f1c73687e10926125c97647e1a3de20a4993924f0366015c8f546d9a3de20a4993924f036602dc02b873b0e6e1af46e987e124921b3c8e886d904e60a7c15181f72406090430b877124aa0f1c6f047718ee23a5c2478ea69bc3074473346d98d7a20a499386d900ae00cc02f8779112a1f7416d935104ea383a36cc82903a202dc36c8de08fc3374c8f78829264e493c0d980b700ae1cc435d93470c461f841399341055609dc72b81d31d6a352c96f92030eea3a7c44c935f26b31e2c0554e578fc24d0413b827310524d1c05b87310d76188c35e91ef264e493c0d9805726b24b7c7498e571a9e123c9018ea2a6b31f849a08277055620a49a380b70e621aec35e81d523de4c9c92781b300ae1dd43bc8899112a1e2c3ee80ab26a64d442478d39269f480c73052df815e02cc02b806726ae) (ReplayFast.packedGroup 6 0x1d441b281bd0f22221440392f3076139d63bc934500de06f49b282a900ae150c15f8e33018a02ac3c588990eea02d49838ea7059239843a893990bfa4acc8a88e75006a10b4031843f09fa3a6a9ccc0ab0f26218444386c10d4d4d963bc85431d4e4d140de806f0d2e015c9b28e19056e4ec473093b501561e44442880727314ed606180c5276a36da9d8ce190e6a0d943a888eb0172036c9d853a99d4e1ba4370873527514d963bc85431d4e4d140de806f26ca031405e8e33266235129dccdfb248638ca9d4c63125662eba9ccc6970e6a4ea415b81bd0e6a0d943a8939911d60ebc6db80b901ae0f24719536580ae1cc439a8079260e09c46fd802903de0aec8fe85fd08524aca979d399065236dc45bc13d1c991de6037869700ae1ccc39893650ef222dc03d918726fa119c7478e1d07ba39f401a84352406352c05e916305520b141678e3b1bfe09dc0fa824f00c64b243e751638e623ad69d686b6916f1de49b2806f00ae1cc474f88b705520b1416782d1059638ec6ff8e671c3a03140fa81bb27723a3c75a844d25e6458a75ac0570e6202ac8fe878b0bfa226435991510eea1b0c73e92e91d694ee6398848f23fa17f430186b30d863ad245bc7791d3e4d9403786970e621cd435b86c70d8638ec9c08eb51c3a4ee40da8dbb01b222dc05c53b98556031439886bb0bfa015c9db8e8f1b4637fc0fa927f23fa1f0c22688950f9e09529dbc0c5091e1a729d9d3bd0f15460e3ec93b89d270b7c8c191f28ef301bc3998731037a150c9d980b505520b1416782d105961de470793471cc238a46f8846308e6119c06293c507a64a2c7358e818bfa1b0c3594779a7660b2c16782c5055202d42a181bd26ca01bc39987310ef2461c231920308e6119c1e98ea3278e4f0c361849b276e3a0473884411d253a0621d84351d014f0e02b87310d6617f49458df9278638c2945c057092a4a2c9e053c7818a02f469953c180ae20643e1841d086a49fc6fa4ea38a8606f403780571a7a4b4c70980bd005e12549e0477985960b3c16282a900ae38647198dfb018a4f0c35e86af0d863a8c9e28e8722a239d401a844100c61de444a87dd27714f1606284950c061a729e1c1f50e621cd435985fd046247f43e18589112a2ed43e78805049e0b5c1d753c1886a20a641480aaa77f10d449b53bd91321acc3ec93bb8d7a4ee61e482dea767150c34b87310e6a4ecc35b93ad27514ede39a8b950b062e329dad22d1c654ece2a193650d2e1cc435b86bb0d8e1b0c2fe938127664eb4462c6970e621adc3639381276202e4719873b0e6e1cd446253b38a8606f403792d31a7a22747108495017a0abc34e48c580ea3514151827711894ec67198e190e761cdc39a80d9019e36dc9d7cd45054646ae13b91aaa75b1ccc39893aea7031cec39b87310e6a01e41368271017207e49c05393800601829b2d365275a0b449c98e66a75b1a5c39a9393077a399a9b2c16102c601bc02b9365275a0aa416282d105964d3c707936d1c5202f40178277252e02029d6c6970e661cc435b93ad275f01ec9ca8462a75b4d942a186970e6a4ea61de8e60a7271a5c39d87370e621cd41b293931c394e9616883bca7431ba437087310e6a0b4490a83c10d760d043165395893e02e29b2c6970e761cdc398873506ca4d946e9939380f20b2c136827103f21adc05c86c72703033c153537d8e6a01e439882cb04e200a43998466a6cb0d942a1816102c601bc34b80570e661cc420b849526ca03649bd8e191a7a01ec23180bd005e02e4234808305524a5a9b2c495082e150c03780570e661cc49bd8e191b4e34f403d8463018600bc234929905520abc9b2537b8dd21b843988079260e0b2c9b4c6b70d764b7e361862c90531e3c96480628d2f1cc405b91ef0d2e031405e88291b163484901930125bd4d9e39886b71b461b1c7184829838620a29aad2031a954d3e7338d390a864d3a69ece1d1a5e150c9b3489d8d8e3822414c697017a030c41493270e661cc46d38d25240636dc69e8dc10cb64d541cc889d0a8629329aac697018602f4692920310524c9c6d38d3d1b824e4c0e88dba9a7b1a5c06180b70e624e8435b4697905247bc05b87330e6234f434b8d93230e368c96f469783861a5a99cd2a91cc149be3a8858f23cb1d945fc4d6986ca05aa34bc1d10d2d27de6da93390ee11f8600380608d2f34f441480b70d2e073c937469793ee20a434b8d3d26aa1f848f79327249e06cc02b80ab039e1e44442885f0f1a226c41287cd0f3e493c0d980af0e661cc46b4816902ce00446b783651cbe39b48c392871cc135be3c8888510be1e3444d88251c1e4b4c70e8e2308a21d44234858f0b4e12926b4c1b3015e02cc3998731030635dc8f28d6f1cbe36bc8c38185030e39846b48d390cb6012c22a8469012135be39987310e6a0d946b78ba31742461c9adc75126b547966e08e6d23ca0d94139816b001e093a6bbc7331c1e369c70e8e230ea2163c0ec8bf88f2b1e5405547e19a7a1a5c8f78829264e493c0d980b70166015c39987311aee07140e3934724de374c9aa80ab0f221e4c4428861100e221c4fb87e1230e4d7c1b28dbf1d3e1d441d783b1064e1d8c12285fd0d4d36fe1b287310e6a36fa9afceb70a86477a3f0d3271ba60d9439987311d2e3a3c2a187511d0e0ec423383270fc1)))) (q (q (ReplayFast.packedGroup 6 0x18c44f9c60513e522de75b86970e6a22dc15b849700de015c0fa860523f92ec673e806f03762ec273ec0bd26a92ec675b82b70e621ccc8c38e8f092e01ec02b80ab0f1622643c08bb11c76480c72b8d4a97631cc4399918717623adc7478497056e015c055878b11321dd43c7889510324a2c75b8e8f092e015c6ff860524a10f263bc80871d6e1cc439983b1230e3a3c24b807b00de38749838dff0576181495783c91cce06ec73e52af810e38741d880c527860afc71d4e7d97621cc43999187126e3a3a5d8c7310e66461c7478435229639f21d8c779010e3adc03786971d3e0ec405d80c3018a02f46dd8e3b1a9648b403a8e670d82387432d83651762490e16080b897631cc439a8bb3018a38ec05e8d4b0d82387404d8eb71bfe07d412a87cf112a1f0c92186990c024d0c5d852438136015c93f522b9bfe3adc37486e10e621cd47478631230718145d546c1857e4cc21d8c779010e3adc74f84930d2e1cd41d88e670792387432d86c1116f487c6ff46c1810e0f2470e806f02b61cc439a84491c7629bc92192e113e9112634b922a87931a5c39a923687631de40438eb707624c9c6df8e1c87631de40438eb7092601bc0dd8057057a02ac3c6889b0f9a37fc1d88e1d0cb60d940fa82548763021c3bc8eb7092601bc0dd8057057a02ac1d88e3b0d820af4055878b1132460a1d8c0790f1a226c3b4878b11321e04043806f00ae1cc439a82bf266209b41388d4b04e607bc0179365010211240af8014810f1de41e48087116e0ec495780bd24924d3a957c0870ef20f2445b83b11ba60adc03d9345037a01bc02b87330e6202ac3c588990f024abc9248e291cae4d3a957c3c9116e4a2e34b8ea385824efa1d8c1bd00de0d9475182c1273201ec39987311d46119c1ee83d300520b0415a8249230e4d1402b873b0e6e1cd4055928b0f1e1e443c98751112a22144308819100e221c1d883af24060a8c54593410d4e4abc16b8e30a6830c9c2fe8242a55f015c353841d05ae10d47164ea380f61a5c9de82b504921cc43999187268a1a5c02b873b0e6e1cd40558791110a201c751928b0ea20ebc901914b275a0a8c5da8a8b05ae38b45ca84351c614a2e9a282b500ae02ac3c588990f02390403d87330e6234a472bc27726824d9245bc08707921de49d188b71cae02f49a782c32731395e3bc83c9010e4e8c45b8dd300f61ccc398846707ba0f4c1549187268a06f4037805701561e2c3c78899112a1dd440c92af05864f2c94586051cae37d2957c7791ba6015c9a38df12736397245bc07b0e661cc423383dd07a60aa437091870dd218c49a281bd00de015c39a8365116e02ac05e92bd1a521d445d78605255d22de39a88b70ea227ea45bc78f112a20649a280571d2e3a1445b84350b0e106a9d1c3c90d2e4e8c9df9398a747021c3bc93b91ba60adc39887330792461c03d9345037a01bc34b805701561e2c3c78899112a1e049e493cb2406452c231846708d20f4c05c93c101b218149d18da4a797397c6fc92431c614f2675183c8a77f01ec73a53b98ef21b8439887330792461c3748631010e06f403786970e6a0d949dc8751175e2ecc34993ad17694ee69dc80bd1a514ee670381f5056a1cc4399918700f64d1402b80ab0f161e3444c889b0eea1f341278ea31c82478413b83dd1aa611f42324ea380f61a5c73ac0db017122de39a89fa810f1a5c39a8087116e4c9c90f8e0e916f1de40438dd3079201ec9a281bd00de1ccc39888b71cea0aa416482bf08ce4d1c6f88e2907ba181406293bf1cb939d645b83c900f61ccc3988735277139b639886950d324a440b0899a9ba747dc73648b78ef2388c6f482bb079201ec399873108ce0f747514087879201ec3bc9345037a01bc02b873b0e661cdc39888b70552118c2338469005200741e983dd010e4c9c1608dd31c26382401a8435018a34f4055807d0f160a8c44c8781101e02141fd8dc90bb2089a043c3c900f61ccc39888b708ce00a415487351cea0afc13780872733480c9e3408784e61de437087310e660f248c386e90c6201ec23383dd08c64d140de806f02b6015c39d87390e6a1bac055878b11321dd48f087512406021c5d98baf0d262ed424d8ba70b022e74286813f027206b46ad8958810f01bc02b80ab0f1622643c0873100f61ccc231846902c2021c9688d2b1a6618149cc51e180ae3a5c72b8e849ceb1de47118e75017a34f245bc3c900f61de49a281bd00de015c3998731278622dc9938dd31b6602ac8a58e1323c2119a9e1c07b0d2e4ef605d80b8916f1de41cc934d0e621ccc1e4807b268a06f403780570e6a02ac3c588990f0222dc73a93b984e200a42335365805e021273ac7510ef24d1403781bd07324d3402b80ab0f1622643c086e10e621ccc1e491870dd218c403d87351ba637a43028baf02c234f40179341010522de03d806f0e661cc439a8e2304da09c4139802903f211946f3846908f200cc0428d528793150c3bc9345037a01bc9b28e751c320f2473082cd05864ed49dc43c98a8639d470c936505521de47539345037a01bc02b83650ea222dc1608e33018a02ac3c88885100e0f241d748b78ef2150c75387511cea38641b2936505524d140de806f00ae37ec97980ab018636dc9de8329116d4ef61cc86ed0dc21cd459d93b1827a0d22979c5431bf6) (q (ReplayFast.packedGroup 6 0x354a362c6e90dc21cc4362415f810e1a5c39d87330e6e1cc439a88b704920d94473844700f6461c23185a102be2e444958ea31c624af49b793a300fa09dc8ef86a105462a2a495c07b0e661cc404391870d2e1684124815b0e761ce439b873512ae4cc471892bd00fa09dc8a682a31b6a06b40c3892a92af1cc403d873308c6461c223815b0e761ce437486e10e6a477c31892bd00fa453424d89f7035a255c73689589723057c04388e7116e0d9424b894f172d2a161679162929f01ec399873108ce0f7434b85a108c60d94124873b0e6e1cd49989203229a16c424d82a3129e34a45c88a8505ae2dc2694c439086a39e24a7c73b0e72056c0d687351c5a34cc6d58435129d2e5e03d87330e62021c23383dd08c6056c39d87390e6a3a1423c8d29086a45346e081ad129d057e39980870d2e239c2d085a509da01ec398846707ba0f4c2318469230e22dc15a81bb00de015c055878b0f1e226444a878110322e5c738803502be4ee47518e31257a09dc042415f91ce01ec3998731010e119c1ee91870d2e16841e985a509da22dc15a806f0376015c055878b11321e3c44a8819172e39c401a878d11361da43c081f5002a057c9684b9780ae106c21c84350b6239e2473c8b7010e1a5c5cb8ead11ce4d4a6d1c2cf1b45239e04388b7172e3ab41b28493089a239a9b7c2cf26dd239e398873511ce1a5c9d3933126854e9e34b927927471ccc39887351c6245346da9399878e2e029b7c73109361ada998c2c51ce93ab639986970b42169c1b281bb00ae105c24787711d3645344628db7058a38cc1e38067259607825cbc8b7010e1a5c7568b971b7e4d4a5cbcead116e0ad403781bb00ae02ac3c588990fb20e640438697269e4cc45cb9353a4f23a1a998c731059e1adc35d93310c2249849a9534f8d2e4d0a998c2c105aa4d9a5cbc733010e1a5c2d088b7056a01bc0dd805701561e3c44a87c30f1a226c3e683650e621cd49dc81f504aa112c9a193070d66126c5cb8b73074647ca983c0570bfa47f2756c8b706ca021c34b87330e6a3ab46df85a11d361d345ca4e9b887216c474d4ead916e0d9475693071d4e0b3c4625307916e0ad403781bb00ae02ac3c7889510321e3444d87cd0f3e021c34b8733089e4d3c16785a5260e1682756d331116e0ad403781bb00ae02ac3c788950f861e2c44c87d90e623ab47538dfb1c6649fc2fe93bb0d653ab645b82b500de06ec02b80ab0f1e225440c878d11361f343cf82490732021c34b87330e62113c6fa85a50b420b4c276841b084610ec21c85fd0d6616c43618eaca66322dc1b2933105824d3c4628ea6a69f22dc15a806f0376015c055878f112a20643c6889b0f9a1e7c043844f1be94cc620b86e90dc21cc49988ea70d8b0b1435b86bb0d8a18b2998c8b7056a01bc0dd805701561e3c44a88190f1a226c3e6879f010e1a5c399844f1bea16942d082c5260f13b420d85b1256310e47584df58d2e015c39987310b4a1684276841b084610e42fe86bb0b623ac245bc1bb010e01bc39987310e6a4cc4223807b230e118c233846900520f7445b8db326fa09c413782bf04e637d48ef8e311ce200d495e92b1274537d63988733230e125c7428d2923c200d498f80849b6701ec399873108ce0f7434b844702b61cec39c92d31c26125c21a8e232406458c8a68d2f035a0b146d381871c120f1c4ad48b78e661a5c2d284ed00f61cc423383dd07a600a48c3839900ae1cd445b930726fa09c49a682bf01561e2c3c78899112a1dd440c91e1274e015c20d8423086a18146fa48b78e661a5c03d873108ce0f4c223805725a622dc40c88950f1e02ac15491631b654cc60438697113a4d3c99882bd0376021c037869700ae02ac3c7889510324e649938e1926de4e6e99383d9116f1a5c02b87330b4a1684276841b087222da9ccd331010e4dac9cc939b010e06ec03793aca7731a5c93c8df8a75b0af402b80ab0d2e49e49d3c0790f1622643ec87750e621cd471893a304e609bc0fc93771bb14e8e15e873305b20f1c8a68db4a7370af403781bb00ae02ac3c788950f861e2c44c8775082e4e6c6fd92b30462001402f539b80de015c055878f112a206434b873307b24d542d285a109da106c21c8dfd8b6237f29aac3d900ae02ac3c7889510321a5c3999354a73301e434b82bf1ce94dae15e806f0376015c055878f112a206434b8e191bd24dac9b7d2791c2d4dae34b80570e660f649aac60524a349442115331810e227434b8ea726624d3e93c8770a663388c03c930707324d340dd806f0d2e015c055878f112a20649989343a4f23a5a998c6970e660f6499884391d624d062d885a0a6631a5c02b87330836494627685a49cfb1e2c44c877526ee4daa44ec1bb00de015c3989251264e0b3c6d186b71c2e4b8473e8819112a1e3c05582af1139494634b83b1255e4944980d27925c30f249bd8e168793105c24783c8a55f0abc15c8deaa4a31a5c0dd806f00ae1cc4055878f112a20643e18e7d24f2385c92882cb26dd4a2e1659380a4a3015c39887351bf2385c03c82cb274d39f639986970b4a13b42d080570e621de41ec8423083617f421c86bb059622de2d88e1a8ef3105c1e4d37b1c310ec639882c52601021e39986e90dc21cc439a8779010e3adc1d891871d1e0f2473e8bb11cce22dc0b192491bfe) (ReplayFast.packedGroup 6 0x113c16086971ad206ec9b7922d24c23a2a6b4c44f05821a5c39a83bd1ad2113c160932705aa021c34b93671d464ac474d8e7c9d47374c06d93bf267602e274dc7330e6a4cd273ec7331c46383c3a880db121202e26fac7330e6a0d943a88ba29ad3113c16086970e6a492c22782c1264e021c037869700ae1ccc1d891e301561e343c7889b112a209440c926f1cfa35a45d885a11d46496474d83d9255237d273ec06f00ae113c99382c10762478c05580870d2e1ccc39a93351cf949be7078dd3277e4aa47304e7d8f22221442f80870e6649bc73e533b92063982958c2c1264e021c34b87330e6a3a3c2d292b1266b0d944708e74a563141c70b4e8f8e661cc439a8e8f1c3a3adc8c38365272e3a7a6b4c78f112a20643c6889b104a1e7c2279327010e01bc34b80570e662ec42d284ed1d46106c92c80111ad12ec6043806f1d6e38745d88e9f25530f6494352598f1e225440c932727363862745c1bb037a399a6ecc0571bb1019e02b80669ce322646ecc77500cd113e34b87352446113a55ac05700be001411749f3a4b202aa3f0c2b323e5113e22780db010e1a5c4f98e6707621b643f049f3889e036c04386970e661cc41d88dd30db2397c8c38e61120602e415f92a892071ccc39880792716241a36ccdd31be21ccc37486e10e621cd420b86050c62240c6568b9f196202e434a82bf195e383c170824d1569113e0438697089e1b641d889f3171749e44fbc7330d2e1684043815b0e761ce43b89203229645342d881ad1ce227dc745843f12e527ce39986970b42021c0ad8735082e125c3b893bf229616c415f8d2926762e2a36cc7330e620ec49a28eb7092e124c36c93a2889f113c0dd806f00ae1a5c1d8934d01561e3c44a881913e637f43c588990f621dd439985a10b4e453493c8db503ba4ddc0c181871bb24a946a049f38e661a5c2d284ed0b42015c9a785b1256227ca227c0870d2e1ccc39a83b1089e37fc703875101b62e8c48480b906ca4cd2227c1bb00de015c1d8934d01561e44442885f010e1ccc398873526f2105c8c3844f27560d945d0935b17454eae34b93ab279b38749e5c0db274d4eae0dd83b1010e1ba437087510b26163c27685a701b64eaa9e1c187131d113e0dd806f00ae02ac3c6889b104a1f343cf80870e661cd473e91df01b60d940fa844f08a223840b4824f08d201fc0c18273012a354a9bcc0870d2e1ccc37486e10e621cd431893a3278618146568b9f19620d943a886951c3a4de465753c98ea2164c6588419187d4f0e04387330e6a3adc73e93c186ca4eee3a78ba2a75b226c41253a780f20afc05c446380f6118a9c9d39302d54e8e39986e90dc21cc439a8e8f1d2e18c43a88cb1174632d43498365196e385c9bcc2bf26f14e8602b80ab0f1622643ba8063000a47f29bcc7310e6a01e413692d185c602e2954d2a91c1d164e3a88592a4271d4452749f3882e106c21083d307b239e49598ea682bf34e43608e0e82bb06ec043806f00220f640b583650ef1021e34b8735010e057c0ae80c3018a3ad4911892a82bb1ccc04386970b4a27cc0ae4e6d8f6207824f9c129077524be1688697242505760ae80870d2e057c3f0d2791cbd057604387330d2e169427685a102be01bc02b815d125e27cc6e99249092e38a49d18eb5056210e40da87e093e7105c043869702be01bc39882cf0d7639b42fe861124c2458c9b793a11c524d8c73593b71cc124be0ae841702be021c03780570e661ba43708735125e374c31884971bfa2e4440c88950f1e02ac0da8163229a27cc6d24eb58e664b42497c4170e66021c34b85a102be1cc49b49379091e24bc21c8e9b27460b4475a492f882e05749b49379091e021c399815f02b61cec39c873712ae0b441658e291cc2383c901914d1a720a8c0d68daf030e09dc4974957882e255a9b4c6e90dc21cc41549368a6f3105c04387330d2e16840af86e90dc21cc49bc843927460b449b453a38b6239929bcc417010e1ccc34b85a509da01bc02b93790fc302ac3c5878f113222543ba88190fc2106a9bcc15f010e1ccc0da895705a24b468a68dae92af1ba4370873126d1057620b8733010e1a5c2d2815f00de015c39a815d1d460b0493089571ba61dc473682b726de02ac968924b1cc14dbe39a81b5249636ba968c3d9058213b434b80570f1e225440c84230bfa0904010929181b6490a736d3270e6a492c707495785824de20aec41702be021c037869700ae1b146e984971cda37f440c88950f1e02ac0da815d24c236dc6d782c3277d05760af84170d8a374c24b806f0d2e39b402b80871bfa206444a878f015605740b181b5102a22643c0815b0e761ce439987310e6a111c4ab88e700fa00bc041844b12aa45340d64dfd892e105c39986970b4a13b42d080571bfa0f4c1ec8e7925663a6c2104e798e661cc41864e6d8e6a0aa41de934c9bfb125c39986970b4a13b42d080570836108c21c86051bf929ae5328a6b0d3e29ca5d6ca6314ca1a545344b978e6a4a445d64b9185620aec6f5415f810e1a5c399815f01862e448a692791b692e46043815f018602f45c88075018a24ac473836501761a5c921920312ad2e46399914d1a49255e20b87330dd21b8439887350d8a18c48a68db71b82369432d918292571ccc8a68daa91cf1ccc8a68da70d82349245bce230d82))) (q (ReplayFast.packedGroup 6 0x1a7c9288bb0972335fc6a98de700a232ba597c69d0ef201bc02b8907089e057499391d101561e2c44c87d9010e388c5978e0f23a21ccc3988e0d07862fcc5fc869505bd2cbe0ae93271c1e021c462c3390f272cbc9bf469d8ef201bc02b8907089e057499391d101561e3444d87cd0f3e1cc41678793118a1aec6d185fd0c22397c34e8e6a918b0b3c043806f0d2e1ccc398873506ca23840b5800f049e09dc8b186bb017223142fe8611019e353c6d193b71a811e4e16793270e621aec6d185fd0c22385c34e8e2082bb1de4043806f00ae1ccc398815d269a02ac3c5878d0f1e226444d88950eea1e7c41287c317221e4c6078e5f1be2374c8c38e6124fe4a1c2fe83d722a23972607c77900de021c1b2816b0006242602b805e8f272e443bc806f00ae05749a680ab0f22221442f878d113620943c588990eea241c22780870d2e1ccc39887931cbe37c4707918727023984058890922a2397401a83d700c6114421f8469085a399425284ed09f2169c2c68e66921301e4055878d1136209439887350bfa47f40f7801304de1144139846923d61af4253479397221de4037805702ba4d34055879310c2221c3c8888510be113c04386971212381c6fc8de9277237fc9c085930ea2163c05884ed0b4e38fa484cb910ef201bc02b815d269a02ac3c588990fb2241c0438733121201e465985fd181e293c39987310e6a1a7c34c8ba107420b7a607c90700de015c055878b11321dd48ef8e9724b245440318e85087e10b427e8eb092132e440ae8907089e021c34b873305a6388c969844726d63a3c3a88909017203646078da6996701e4055878b11321f64398873513e647f419381ef165e09bc13982d897231de4037805702ba4d34055878f112a1f0c3c6889b0f9a1e7c3c588990eea241c20b8b9119660d946f8939f1ba532ce37086e90c62021c03787330e621cd45d08ba311c205ac0b48b9f001e037c0c1869f049e35fc8f0827304ee014c6a98caf819e023a5c8c6e102ba1ba420b8631269a1de4483808700de015c39987310e6a2e446f88e0f1ba601e43028cad23fa32c40f7869504de09cc8f54b91810e057437086e9082e18c43bc806f00ae4d340558791110a217c3c7889510321ccc5c88e071bfa4f246ff4b91810e113c0ae86e10dd2105c318877900de015c9a680ab0f1e22543e1878b11321f6448386970e621cd46598079270202c45c886bd23d60b7c1398b2f04de0c9c0f7822e97231b8437484170c62021c39987311722181474d8cae9723021c20b806f00ae02ac3c6889b104a1e2c44c87750e6647848a58ea707b22e42659c4170e661cd471192cd0c0a2e7c1d48cb082bb1de4227806f00ae1cc40ae8d6126c602ac3c588990eea32cc72f8df103ea4c1c35991510d8639749748e6a996701bc02b80ab0f1a226c3e6879f120e021c399873506ca2e8c470816b02d2003c0c1824f04e609dc13a8cb300ae02ac3c788950f861e2c44c87d90e6247cc98383a325e1358622786971ac237169458e0e9ac31de40ae8907089e021c03780570dda1b8415780ab0f1622643ec8ea325a637a46b086bd05be4d4459793b11b4d3586037805701561e3444d8825010e1cc435b86b301624c1c2538013240d1de60dd81b51d6a3a2a0aec15d089e4d8c483808700de015c399873501561e3444d879f0f9a1de46f8836511c205ac0b4800f0306093c139827704ea32ce69592a71b891de63c788950f861e2c44c87d900ae1cc48f9927f064e17f430186b30d7a1b0c16f8b2f1cd5057620b8907010e01bc02b87330e624dec9b48e0f037602ac659878d087610d444d8e211c261e7c41286c32296057435b877901622e462288469094d241e22780870d2e1ccc3988907172239046b09261249739f4704865b149939f616493809ac349246f58e410e661ba437084170c0a18c45254b91925e241e227806f00ae38a40dd89071c820af405587910f262214430885f110e35847188e291c820af40dd80870d2e492c71d8b910b261d4470484ed0b1e4e042d380b11c7f12ac35e86a70bfa10b26b0c44f1c5206ec0378057120e390415e80ab0f1e225440c878d1136209404386970e6638fc9938e091ac22e4421c8bb1268238da71fce411bfa39f2483c44f1c5206ec3988907264e0b3c9b38e090d6e3584361843b1c7d241e2278e290376021c037869700ae1ccc39a92af01561e3444d879f120e38c4945924b26524eec71d4907889e38a40dd808700de105c9bd8e09265235840b5843901be241a930c7330e6249c292cc06f00ae02ac3c6889b104a1e7c043802d000e000c002802f08a2059c92c8d5308d2060c1398096a4b301bc02b80ab0f1e22543e1808723da08bc1938b2ea4971a5c93c4ea38d2e4a2a74dd29d195939f620b86e10dd218c43998e291bd6390471d8d698ea218146584d6180de015c227936301561e3444d879f0f1622643ba8249010e4ca49c94cb380de015c055878f112a1f0c3c6889b0f3e1e2c44c87d90eea021c3988de91c1e4e8403185fd00060014359816b045e1af41cd82de995f1ccc3988cb719661a7c6574b919c5237d4720422da69a2e4411649079c6e04e46b0444f810e1a5c399873105aa113c1608d691cfa4d749b38e9b1ba6036c05c89090d42241a74dc0870d2e3a6a73ec2c1082e4efc1d887709ad3) (q (ReplayFast.packedGroup 6 0x2a1423381b702ba16848f785b31b01119e3988733230e01ec04386970e6a2cbc043805723de362c9278d9f018a125c055878b11321dd473c83dd23b5018e39887330ee2461c043869700ae119c04c80a702ba169473c84ed07a60f748f784fb1b22364c694803511ce018a233c7310e661dc48c3808708ce47bc6c9446782d21dc4398873300f61a5c39a87bf0303060401384668f7f4abc3df8447010e015c6cf8d8b1b0e4ab424b80c51cf20f746c8843527421d9c00582308f7f1cc43999187010e1a5c02b937d1cf2009c1ee91c51b22362c6c98d871b1200d421a80c500c61dd444c87bf24fe17f430186b30d8636723b8c81512ae1dc440a8169269a47bc04386971b3e292c6c58d951b26361c039849313ee49e40ae49f7818a015c055878b11321dd4062808713ee03849238d5693ef01e4043805726ee017c6c2802d006a07e401583db1b211dc640a877112af4c9c8f78a4a92230f1c0ed4771902a05a49a691ef082e1b8437486310ee2021c3998d9f1b2a361c488860500e6021c6c580c526aa36643a88a68902b021c34b87330e6a20544fb82cf1b46364c03b921b030202e4071895693ef20540b491ef13ed255e39d873912ad27de95780870d2e1ccc6ca8d931b0e49d40438697251636240fa80731b16031402b873102ba366493580ab260e4eca4abc0d9019e06c240ad1ef02d2021c39987311b1636541578073102a0b3c35d85fd0c2236749db8911836e05748a68d80902b0f642478169010e362c06286970e6624442d088150b62365a40ac7330d2e169427680570872106c73888149223021c6c38957059636240fa848f00e60abc06280570e6205746cc93c523fa3a046ce4907a6c647447044169810e4bdc34b87330e621cd41d889071b1a374c03b8181004e05a432d84671cc105a64838169057e383a483c3b10d2e244499382c1120e27da488c0870d2e1ccc39887351222293403d9187165f119c6c98027030124461d8934d010e1a5c02b87330e621cd448885a509da2cbc223807b08ce00a401383d3238a367c6c392ad092e108c40e88610f8e4c4c043805724fe3622597c7330d2e24442d284ed07624d348f784170ee2021c02b8d9f1b0e3654525860507b24c942118d85103a07c443087c70461244637083b10dd2105c318934d010e1a5c02b87330e620574526844700f6119c01383d307ba47146c88d9f1b324ab421a84970ea210744888819112a1e3c05580bd24063482526c3b123de1a5c9e58a4a920f1cec39c87330e6a241a525c087258527de04392f70d2e367c9df92e2929f388c3028de892570ae46f4490780ee486c0c080e30172033406b81b091cf106c227d2330ee905a604386970e661cc439a8d8d1c1e01dc93b818082bb06fc8f78d98810f1a5c3998731010e057406180c502d2113c9e38dab24064ed43b6924b23ed1db61689218889f11240b4c44f010e057405e816901861ccc398876d1d6a34e46e98e6724064ce245bcdf11ba61ccc37486e10e6218c472f860519591db639a8733010e253c227c08702ba03140b480c30e66113c4958e291c82484c71d444f82ba02f40af815d017a030c4738169116e1a5c043873324264f32116c7330dd21b8420b86050c6232c43a893cc82d3057406280870d2e1ccc39a83b102d2253c714415d810e1a5c227815d015208b448391f724920f2424b8e7d0eda496a483c92f04591a7602b8e92845b057422780870e661cc439a822d0d3a4d141e4890706ca2e845d186a11d6e45346e08973878e2de2483c15d0d3a4d14399873125d6374c7339187092e27da34ec15d0d2e1ccc34e890726da399c93a8e5e929f0d944f74907845a0d9439a80870e6627ba34ec69d045a0574043815b0d2e1cec39c8733091e12544838e671cc2168475a914d2406452c2d881ad1a7234a40c38972920f057424a848f089e021c1b28907129e3ab2483c2490e761ccc39b87351d3e480c1518d4b04ee2a1a34ec44f1c5208b40ae86970d3a38c4930849124f238ea34ec15d089e123c24a8e33129e38ea116c15d089e021c34b822d268a0f2434e849709262e2c44e48e1878e4dfa44ec7330e6249b234ec7331ba63adc8a68dc1078e280a1e4d2731c8108b60ae844f0d2e4a2c707822d25a6111c248889d1c3908b624a83c91b6638720b4d28b1c1105762278087120e05740b491f7249208b434e876d80ae017439986e90dc21cc439a89ef149e293434f824d0cb61a54525929b230e18c234ec44f02ba05a4924822d23ee241c04386970e661ba437087311cfa37a45278a4d0d3e292c31884170eda4b4a0b4c92f02bb241c227808700de1a5c02b87330e621de40ae932723a202ac3c6889b0f3e1f34412869d165e2ec40b48dd31cbe461c73089030cb64a1c22a8011002611a40b38251030609cc13b8d39019e02520b4d1d10ef201bc39987310e6a0d945d088e102d605a400780df0306093c139827704ea4af45c88df50cb64d4c7474bb1965e1a743bc806f00ae241c227815d264e4744055878d113620943c588990f02021c39987311762374c9548e6100f6480c72b8d3897632cbc34e877900de015c483844f02ba4c9c8e880ab0f1e225440c878d113620943e6879f010e1a5c39987310e6a0d945d08ba311c205ac0b48011001e037c0c1824f04e609dc13a8b911bea) (ReplayFast.packedGroup 6 0x2bc6db921d0d2d119e0ef81c303be074423347718e761cdc151806319ee253c67d446782ba1dc4233892b1bfd077e0ae80630dda1b8439a81df1a1638cc70c836511ba054c1a48e4d010e0f0c59348dd80c61e4e6858db7248a1a5e70c8e330e761cdc39a93ae83bf077c3c9813b0e66453403186971a2522de0318cfb0d8238ea3c9c733229a38742a1815f00c64ae20efc15d255e06ec03787330e621cd40ef8de91bd636941b283c7018e23745c08b79089a150c0558dff049f1e2c2d088990b4e39b20efc15d255e1ccc02c84670b4216942d3824f019e077c1b28793243a16c403187330e621cd46778d0f078e2e045bc844b16e612146828b7124f210c4684479382ba016423392af0e6616942d085a7049e077c1b285b100c633ec6d58e370f2622dc1e281411c4d22de39887351702112c5b98485093638b43598b71087a10c49ce41df8e6616842d885a70b4a4abc39887351c12369c70d83c7018e1e4c0ef8b8108962dcc93c84851c2e384c2188b708f2704a43c941df837601bc0b081df0f6e22143c893010155093e02c81bb00de1cec39c87370e621cd415181ad11ce0d940fa8943116e255c692827701822a24127844d25ad255e4a783650e761ce40d68735078e253409a8d5a929f018c39a8cef235633924a1c3650e6a36ac699818712b225341d181291285239e0dd806f0e661cc47048d2f1b4e061c06083c7102b077c4b389610f6e113498147bf8f2202aa233c05902ba4abc0dd806f0e621cd43b887bf11ce0d9449788150a8636ec1e380c7170211340558791110a201c9ba832908cd24be71d892b8a862052473c07d1a7a20560a0815e8f7f1cec39c87370e6a0a8c0d687bf06ca205445b85431b7646ac6a548b78e661cd45bc8a87078e09dc69248158e661cd46d58d331c76061c2a189528f7f1ccc7048d2f1b4e38740c383c70a8625823b8c0630e661cd467b8cfb19de454c1b289728d83150c0a9815f8dda1b841a4879282bb1cc439a815d016602dc0af83b1258609c400d8063229e33aa0afc15d016e02cc03187310e6a1b04680815f0ee2383a0afc6c10762374c0ae8e6102be196c05781c303a21b623b8c8e704e11b061d887711d4e018c685815d0e761ce40e181d1024a36dc74f87510f7e0d9470c86c11a8a06b40a08187010e20523dfc0631a161cd459d8141010d1e7e32d8b368ee30ec40af841702ba02dc05987310e6a070c0e88771251e1efc00d804304e21e7a3dfc0af00d11e7e39987350f3e0d9445b8e8f1bea254c3df8dc0916f1cc439a854326be36ec6a5865b030e25523cfce231a5e369c9e18e1c8ee3018c39d87391a32454c6898cef1bea33dc36081ad045b4f0c672415f82ba08b40af8e608d8b05340d5415f9be21b146e98e5f0c0a1b8437486310e761ce439981c31bc236bc2a188b70cb6383c0af86c1030e06b44c4422d82ba08b43628ea725661b8437486310e761ce439981c303a23a7c3a893a919620d940b08e19133a1b040d6422d8dc2057436286e90c6202bc37681d10ee21e7c0a083490f26150c6ff8e53065208b2473c0d3113b006c034422d8a863adc960822c82bb4f2c0ae48158e6a252c4a183a112891dc637086e90c62018c3998cf31a3234248a98d691a25060694b808482bb1ba437087310e6a06040ae92c303763a2c7308df11c1e374c93c865b0c62397c45b860502c62eaa0aec8151b1a1dc40ae48159d161dc693c86c48db3018c68084170e661cc49a38069008a010c9468d5b131511264a183a3129908b63a68b66830308b41d892c30ee204ec11683b125861b6493c84170ee206043998731102a39846d793471ba6196c94784491316061c69c4815a4f2105c961924f102a36fc6fd8db7113a01649a28df525e602ac22480bf1a8920561b29279082e1ccc39a8dc126be4a3c22489530f7f061c6a946d98ee204ec37086e90c621dc4069873b0e721cc439a87bf1cc237c472f8dd30db2181432d8bab02c248844cd47bf8dc21ba431887330e6a0d943df8dfb1d0e3a9c9d486050ea23a7c2d28b7f074604a459a47bf86ca1b84374863101a61ccc39887350f7e169427d879f102a196c5d592c11bf217fc70148158dc21ba431887351c0e3a5c7588ebb086e180c5c747bf86ca1cc439a87bf0cb62ecc3a8922a8f7f1b84374863101a63a5c75b85430f3e1ccc39a83651bea2e7c70386031d751e7e36691cb0ca11dc603187330dd21b84398873519e634046858d1906ca196c5d0915324f218c48c18d088d2f150c03187330e6a4f0468044678282394a116c06319ee04ec70c83b11c46124c6f4805900c633dc6c48181249e369c11680ab017e34bc224c04322bd08b671184931bd20164399878f112a206411692790b4a385c27683d9129e108a116c791110a217c3c6889b0f3e388c249806319ee034c6f48e0f1c3a150c6bb8167045a00446b7418183020ad41598df0830324ac70740879bf60ca472640638e6a1a5c031921f0d2e1ccc398873508ce01ec0c08063010e1a5c39a8449246e3622224c449010e1cc43998467230e111c03192f70dd21b843b891f70c624ab492089b7240647fa233d1ef08cd1dc6497806288cf018c34b8735246e018c34b8735274a292a224c44900c7021c03192f882d3123c6d18e5e80c705a404386970e661dc40319327120e))))) (q (q (q (ReplayFast.packedGroup 6 0x374c32d80d500d201140238043251a0a7c6e48d5b126905a67148daf018e06d40318d01264e241c39882cf1b4605a472f805b07b202ac3c7889510321adc35d86c30bfa39ac20e8433238e3972226cca90eb22fc21e4c15f010e4c9c0318793010e057c1e4844d08ce1dc23c6c1f7044d1dc606a93271c12388c6d383c7243a369c39d8739035a250c697444d810e057c1e481bb264e241c9278731059e368c35b86bd089a119e1b2914f0e721ccc39b87310e6a0114021928d0092356c246895312aa112c4a8444d9c12369c9708e17018e016c8f443c9a64e018c39987310e6a33dc67d8cef0ee20d9423383c7059e368c5c08b790d6e342422586c316e6345c2428b71086634120afc08700c61ba437082c102be0ec41e4844d1a010f261d8815f010e0b0403186e90dc20f242268d0a8db3006c8a743c98762057c04382c10dd21b841e4844d81a6113436286cd0c4e227412046c581a61b0616082ea889b034c39c873700d2005c00e8043009239d4213848d0b3212921e4d32700c634646df8cf682bf021c993924f00c61ccc3988e8b02be34047308e0f1b5e399c06984910a860ec46e991e30cb6241436c8e5f2552209444d878d015602fc90e8d3882bf021c99380630e6a057c6858db71d3e38641b283b11d4e1d445c383c5028239320afc087264e0ec422683c91d6e387419c815e87934c9c1e4844d889a36ec70e8e5306ca0f1440a444d8a8611341b28df5102a37041e28e58889b1ccc7118da71c1a1d441e28bf88793150c462415da5ae0952043c15d010e077e031813b19d505760438d8700b23654039815d1b1a4abc6c592f70e621cd46c081b7078e031c1e481df2586367c03c849301561e2c44c87d923da4d44139869304de07bc8fe41df818e36341e38d8700b24bdc0ef848f089a364c4708327270e49e20efc0c7036e01cc36086bd03bd1b0606381b700b20f1c398873524aa09cc3608d8900f244fa360c06319d609dc9228d20879305740438d8d1b0e4abc6c58d81018e365403981b700b2366493580ab0f1622643ec806319d64d4435e81df258601e41e441df80b21cc435b86b3059617f49c24087810e077c116c063027634020efc0871be2057471482ad00b2398403787331b5e06d406381df25d602ac3c588990f621f6411686c11c8a0f3416f86bd115a455a360ce291b5e031c6f88059055a02ac3c6889b0f9a374c0318d0101aa1b040348e0f002e0f22360c2ad00c6340439d873903ea196c128827304ee34e43629292845b374c73080631a02399c2a18903045a0f2606a873b0e6e1cc439a926700d2006c02182a704dd08b60318d011cc2399c2a180d51ba6240c6d781b500de38a40638df100b20ab497580ab0f2222144038e0f05a64e3c05c41df9c5236bc06381b51be20ab402c806f045a39141e683c91cce077c055848f1cbe1b040fa8b4b1b891b060638059271249e20efc0c7055a1cc43c588990fb20b7c35e81df0d6e0b2c70743c980de1ccc39887350922150c8f688f116f22fcc139824d227e383a127c2cb0d75077e3c788950f86077a116c063028234020efc2ad00b21cc435e86b30bfa49fa043c733045a4534043415f8e621cd41b2879e810f08b40ef815d00c61bb4370815f1a1638cc7538e9f0ea2054c1a48e4d010e0f0c5a8415f845a077c0ae80630dda1b8412788b702be344c6ff81530692394c1e1832911cd057e2a1813d02bd093e0318d190d823ada116c1df02ba4abc127822d1bf638cc6db8059078e031c1e481d11d3d08b612781d102ba018c116892f19f5205639987310e6a2de45c085430cb63ada127c15d03be4abc0dd806f00c61ccc1278d0b1bf638cc7538db700b20f1c06383c91d3e205403e85a1115a1edc442879125aa02aa40ace331b6e031c037873b0e721ccc3988d45035a061c4b689670b421a842d39224879336dc75381bb00de1ccc39a93450ea202ac5fc8b870f16058444c87b103b5093e0ae81df00c60f241168815049e491467748e78e9a2d42127d2af037601bc39983c7018e093c70392c50b4222b43db88850f2202ac93c9280849f031c1e381bb00de1ccc02c88e70926093c05548e780b2031c1e381bb00de1ccc2d088ad0f6e22143c880ab091e4d0a456c5a703c120562bf92af037601bc39d87390e6606b42d085a50b4e13b440a8da51b824e346928059018202ac3c7889524f2206493d8db4902b06ec03783c7018e239c6958187115a2052473c1bb00de016440a81871aa6124c055878f255622541ec86051032108a40ac7330e622052116c1df045a491403187331a3233bc8a98d13078e1d445fc422d8e761ce40d6822d11ce1cec39c81ad045a37046dd8543131e057c0a68d5a91cf0f1c473892b1a96250e0c3874d12d9239e3998eb71aa6150c0c38960845b018c68c8cef045a344a1e4d2af00c633ec6f58dab079239044958e3b248a01640dd806f0e6634cc05f80ab0f1e225440c85a509da49e493e48dd80f21cec39b87310e6a473c13646978eae25b2233c0630e621cd468c8cf719de196c1b2939883bf057439d87370e621cd40ef8079059609b413881f9054e119c06580b90386119e0ae873103be01e4165873504e207bc00d928b015e119c034806319e633bc95d8059078e4e22233c01b00c6495a0efc15d03be119c0e180631a16) (q (ReplayFast.packedGroup 6 0x17a6e9c1f126ee483c1174dc985ee0c726e2c0db2621370619b83be9b7f0f6c27e84269b77073c05c4db785860b926dac0611b674c7c0414daf8cfe19da6d5c01700d1369e2e385f29b270ef41df838f1b25369602280689b470b1417246cb8d961d226cfc2b7251136762a0816a9b3316cc0f64d9786ca06ec0b24d95877e364e17f917e9b170b0c6c54d9183a620926c6c3d50835362e0e98e749b1303840984d87839e20926c2c5fd085136060ee80831aff1e0c3d94d77974610426b7c013083535a6419846c9ac315043e14d5b868a0cf437a4d57855a180435f86a29aa7171c33b4d4f810203e46a5c79b0f09351633d86769a83141c2164d3d92121dec3be87b724a607843b082de9a7308b40b34bb3818e062c01b8bb286cf0bcc1b34bb384ee2eca699c02f121134be28384269a574d840ed4317862e08a2694c6c90e9134961ed840c9a4300a42074d19a2e6089a68bc6f70e91344e8d980f89a1f0ab430086bf230a08c2685c86523f1342626780fa9a0b463c1114d0185a21ae267fc3db085d33ee2bb874899ef1dbc3f142a18912024a14ec2a10e8a0a72679c2ab256e0942677c1a1011d33ae16883be9093212436a4ce986c60eda672c081171e1e12659d2c900cd32c62f78224995f033c0474cad87b6103a607c0cf090a024a5f9c3db08212ece040878904a11f2e038827503e61f2a5d8c2db0ec60b625d5c1a103461d225d1c3e107be1bd25d0c7ef0fc52e7e900877d12112e4606c84a4971f4b244844b8ba47e1f825c0c7250ca92d2e941841c966f12649a44ab5818e48a23e5c2ab0f950606036818093e701648fe489f80b227ca44dc0bf25310c6602983189133030c55a4897855a4f1234ec2ad0d391d9e02d8766842b044410a489580e24c72449c2af26a122460399286911b01cc95445938932164a445c05b259d22260369320910f1cd48c6488580da4d92032c05700c9018602b806082cb01bc0b2422f80b208ba042c06d01090946038825082cf01bc0b3416b80de05aa20fc05b083d107602d841c810301b4040445380e6114a20dc05b0835108e02d84228843016c210423580b208d2118c059046108ce02c823288a301cc228445580e61152041c06d01050956038825488af01cc22b425380e2094a441c89711211fce44b87f290d7225c435476b912a1daa426c89510991ef644a87bc8f3722543cd486591324d62411c8991105203644c88229003203440047ed901a1fb23ebc80d0fad1ebe40687ae90af219442b484990ca2122420c865108120d643288349043219441047ad90ca1eb243ec88b10f920ce445883290db222c436476f913e1dba43cc89f10f1202e405888890ef202c43b48639016218a409c80b10252186430888690bf221442f484f910a213a3fbc8850fed1ede44287b68ed3226c3b44811913620423ddc89b0f751b5644986d48edf223436a40158ede00523b5c76b00291da63b4801480bf030c02b805e965f0d940dd82b507591f8602c87e0903306d440c4a898e22470a543c38b236d2a1603c9198949b01e48cb4a4b8dee45b24fbc079231527be06a84aa933b03648b2409780ea025a049c075012517d637c85f486431bf419043238dfa0c8a230c07b08c1119603d84648ce71cc4339427180f209c2134c07904d109ae03c826a84db01e4136498f80f244f2137c07904dd0e0e39a83828e4f1bdc39344e58df613922b0c7330ac119de39886768ac71ccc2b145658e6615922afc7330abd024603a8090811f01d4047409580ea02522f9c6f90be517ee37c85fa8bef1be42fb45f98df217e2275c6fb09d5139e37d84e689c71bec27144e98df613a233ac7310ce919e639886788ce31cc4338431f8dfa0c7a192c6fd06490c7637e831c8e531bdc394472d8dee1cb2395c6f70e550e2639a8388870b1cd41c243818e6a0e024c5c077226d05ee03b817a82f301dc0bc417f80ee05fa2b3c7330acd119e223846680c7018c96349898e1e46924b9c6fd22e925861f1842692af011c8af495580c634624a8c0631a25253e0318d0e9287018c685493580c63422497c0631a0924ae0318cfe920b018c67d490380c633da473c06319e523860318cee918b018c67448b780c63392456c06319d522760318d00905b018c68b482585a202e23e5c7cb04a1017e991805e903301bc06f818502c920562e9802a900f19fc3a443af8eaa0eba0d4c6890e91069e0d48747034d20161c8868d053d1f3615780c7078e0b623e3d2630f991f0e2d9916e8f3f16e4255479d8b42168c25e85648f270364253478f857201640dd93750f1e47ca3c8d32f0f8d1e3e3e1889510091e2e1dd80868ee3202c41644678e6a48d4043422d91321e72043d1ef010d077e03680c104f600e4040415f80ee073473a40ab81c600aa043c087264e057c6ca92c31b46364c24783d9045a077c993924f1b1a36040db8da31b26016c6c482b51b16031c055878f112a20643c588990f620f1c167806319d6119c0fb82410bfa07840a1841d0846145c6cb44679b164c9c6c4873b0e6e361414f8275135508b60af8087264e0ec4961415f88ce08b40af446782be04ec233836502be1ccc39a89ef00c645aa233c15f010e4c9c03192a28793070c05c41698052104a0afc087264e493c031873b0e6e1cc40af83c91a0239847148e0f02d2) (ReplayFast.packedGroup 6 0x22fc45780b3016a0edc03588bf11be007c09880ad00f601d403b80f5116a12f470485670ad607b427d839d026e0e7c7bb8351119d0e7e03b90031fea0d44951439d80ea01dc198c8f11fd903d638082f5003e02cc098807b00ea01dc0b08f4320020da43fd87f3107a0cb41a888c901ea14cc2b88573066223bc47680f3096211ac26a40f580ea01dc7a180b3015a07b44798fdb03163e6c09c8115256e23ba035c8bf11be02cc05a807500ee229409c813f12020edc03588af02c23fb2035c901003e02cc452813f028604e4098852f0a6613ec45f88df00f601d4035807711b21ffc45588a311ae23540b081d9073a0e7c7ca8f3b1fc23f9476880f5092202f492647ff91be02cc45280b5076e051409f88bf115e4a3c3ff4901803e02cc45281310a664aa448048a58166007c09892a9114a22d247dcfcb03123e1a478d2991f4e06247a848b58ebe23c2452c0b3003e04c49568fc9117e237c05a83b7116a0cc676b833110af0e6c3ffc3a911f50cc645781610e020bd403d807500d601e403b8e2106d23e6c7f78f430ff61ffc01b818b0fe6215c3af8fdb066223bc452813b056612c42908ed50a8e23ec05e80610922162c8f34ed7915e01e403b816125663fc4801813b027a0ad41d38ed69fdb4a6c7ed4ed7816a01ec03a806b004201dc9468fa120123d2c76b8329006e015c05e89091fda1dd41238e6110ca402c2478623200d4ace03a807725663e8295bc07500ee12c428f84d325673f8c0c58f4aa55b02cc05a83c125594ac642084d292031d7448052ad826604dc45f92ad255f1d7c46a52ada55a22be3af88aea55b4a3c46752aba00640c40c38f86a55301ec03b92a7897a15927acc02f00c24c7c44248bf9eb222fa951c8ef0a3e23ca94ec1e903593d663af88cf8ea623ea464c8cf11aa0d4c46448cf86a20d3c46748d991e60e6c46c490f826e069a45fc01f01663d6409888bf027a07a47f388f70eca243a45fc01f01663d64098807500ee069c09b88bf1fcf1c443954f5980ea01dc09c813f034d23ae7ac81871fcd237e47588dea5373e6c0c58f42a53306140c38f2aa52f06247ab48eb8eb223aa949c7110a6a1caa947c07506a24a4c9478f779eee061c80e529380ee3fd4947c39b074623aa946cfc31ff606247be528b858e07fc12052878882176c50d52838582475293fc04f0125289e51a8a2724fb0fcc50a527b840a081c37a52798dea081c8bf5277a3060e54048527588c20c342b691c2a4e701cc2488864a4e30ae40df9288a4df03040638ec0a4db072c1be8178a4d7035c931c1c50171498636682e6a4b7071c05c52598d9a129a92bc2bf050249560fc8268983b495492b87550eb2307292bcce10ec6308292ac75b0ea61d7c60f4ea7897a3a9a928c5c10bc1493e91a80b900ee45fa7dcc2ad05623ee2925c54308a11e2613b80810f124c62923c65b08a5342601f8d08a483196c352523580f20b2405c522ba30e462433f86728f3310fc267879900c148a616183be8f331e6407d476987ae1da43bb522580aa00aa910c1f304f24c6290fc5cf24371c5c37a521981621ada3e3c2ab05b21f1c98c52138bf21a243458096a40f0aac0f9827504a147f624b85ff083947e60e480e9026147ce27c842c8f570bdc1c9831e88e30df452642ed8e260d6c395419180fe11c43d5819085cf0bb405882e6a3df15ec04681b093a327444e9863d139947a61af831ea3c714f439751e18b7e177a8efc4af0a22134a8edc53d0aea16ea8e8c35f021a0c7a8e7c57109c5472e389864d0e51470e25e8560a36f038c0bc51b38dde17ca8d5c2c9077d469625b84e2a3330b2c4fb51978a6e455a8c6c67b0e91462e1f18428882b21ac43d440b8816007420a5183819e024a8bac3dd081945be393916d8dc617d2740c64d1d0145ae3f6830ea2cb1bc42fc51638c9a17ca8abc56b096e13928a9c2f922fd20ee41d88690bba1b44268513f896e13a289ec4b509cd44de37785f50be601541ef840c9f9312d42724f8585ee0c8275dc4030bf13ade41e87fa9d6b171c3384eb18ada11742af4ead8ade3a9e0b985609d47172c0154e9f8b9617240154e9b896e157a74bc6e30bf13a4e17092d09d1f0e343a44e8b821e13923ebc0f7032109fe3eb827e9d0f1fe43d34e8584c219ca740c5c70be939f6419885486db0bcc1b64e7183f209aa736c07300e239ae2e086608a9712c42a547ab90661eaa733c059103a4a149009289001608c2730c0730926219272fc019044539762b685649cb30f6c2134e57809e02426ccc0d91b31394e1ec843b1c4d393615882bd1ee139160e38e4181b202e271fc18b010138ee37e86f9045138de01a80c508820182719c5cd0ce138c6060846b00760212716c575036138a601a84351c4f1074711c44f00c138868008fc903123e1270ec0430121386e0e480e902f13866346848c9c2f15644c54d7f810235fc0ee4e1381de0be40bc4e0f81a63836024806880bf0f1c0db805e9c1312f42b485950abd381e09884fb02b1380e1ed8d2e9aa719f46a94dff82f205f4078855e99e709d40f98cf29bfb13b42c848158baa20526fdc6190c3e1bd26fcc3e707ca1bd26fac3930639057603882b506ca05726f8c43b0c06019490782309bd7217c2c842a19746103214bc297054137a642985449bcf12c42a24de1878a))) (q (ReplayFast.packedGroup 6 0x22322c9c1bf0b25222e15b888a911300bc444539f8ade4f9a9c5c1cd273d4da60e6938aa4ef00dc9b448ef8ae623ba937c0c524dd47461c991d099d7074c6754fa5819e49da753c56f1d4d36660e38d989d031a0c7404297819e0a5a442c0bd11093ad6399873502fe009c398817d061a072c0434e1785f24f524fbc67d1d6903c60e680f0931f0b244fb490d87223e923d5c10d0f55242e0e68e1691c70b1c4c747f39216238c48693e10fe639b29f8c6870cf61a149f7846308c24f9400e8096a7df4f7c04993ed803a11829f5c6050ecd4fa63bd87b70b5607729f3c1730ac54f963a2874327c705cc2b086f322fd4f86037807106d94f7e058826b005211829eec2cb01714f6e27c8e58a7b31d54460427f84fe22029ebc1330b754f561c58380a7a70b0412253d1804a00641144a8587060e241c68a84a6d70b04066936a99df032c67753cf83ee090a9e6c5c70cfa17d29e4c0c50ecd2e7e5cf8232a78f1dd4030405f8062017a9e2c2f907160e0a9e1c3d5083d4f066c481589c4f033c04a47cd84ea1f323b3ce270ecd4efe0e985a0846b07d411a53bb80a204729dcc3f724a123ee47d9002a70303dc1fb8d6aa52f4e0494b8fe2a76f15c427246438c7e190a628cc4d18a21a4c62a4c4d8d321a5462652c79436190e3218a5e94270fdc1fa8a1299cb00bc67240f181e24b1a9dac0c9104938760648e1ca76707e411353b1896e15829d7c1cd236d4eae2e8802aa753183c21453a58cda49d29d1c2b90652227a672c0bd19c94e860618908a73f156c2d0516587224592492c35f0e51245e48b8925041a24629a0c575072a4d026f0c1b71bc14e760e783bea737098414f4f158582090201ec03d1e2a0b6296bc60525ad4e662bd81b0a6f3062c9bc47bd8f0a1ef410953978aee13a29c9c19502f54e3e25884d0a6c300dc9b0538d83e24bca9c5c55b02f54e262da8748a70f16c42d149f786e227da9c2c2230bf13d9e03680731ecd4e060c581851e954dfe23c8090a6fb11cc8a5937ba2ae10329bcc27b01014dd61fa8513222d4dbe1db836302d54db62208e6e81f7132407d536b852a0b929b4c18b017e020a9b3c037031203ea9b2c0fb26c71e6c3d05361831636026a5c037017e352a9afc5f326bb1bbc274535b8d861ae29acc27b01094d562fe8654a6a717142f9535183e208ba9a7c38f02f54d2e42187ed06294d269a48ef7087e437a9a4c43908623bd29a3c77512113c3621b843d1e1944669a39117088644629a3c43f0882448a88ec435087610e488e534383ea27ca2f1c8ed0bc54a7e159929e9e2b1eec3ed4f119e2a10c478853418d0e1d2299dc03b04ee060299cc467128545062e285f491371bf48a0462f80de226a315c62f0dc618aa99ac5771f913f7e017924c9eab10e48754f478abe05ea6a5c18b1a953b467688fdf03123d52768c18b030a3d1a765c45d0ce13b261c783bc9d830f642284ebf9d7e3b2c75e81871d913afe75f8ec103123b4275fc18b030a3afa6a5c0831a9603ea997c6850cf61182713c013000a389a278c5c309e14ca634185f2a64b16fc2ee53238d161d22990c35d0e5538a61ea8e28a63b1c4c39551ef872a47ba989c38b0e9145061c99140a6230a0417253078ade1d22981c39f23014c0601a843511114596345821d22ca0c7297cc68b0bf521262e2862c89e31c2442484f08fff1d043ff52f7803608fa979c2ad13e51d9e3b38230a5e31bbc3798208a5d709c413582ff25d30e341c152e387aa10c420d52e183e24b5e15d8230a5ab007401180292266139a969c0b10d754b4623e92cf87ba117a913c1b7078a489a966c2b101824a22963c5590fe94b16101823e8f4b114c35188611055000e1b282770f4a0594001800f0f111e963d287a30fa21e1c44a800501014b0e1c79140a583150c0b552bd837e0af49a5478985561e2295dc3eb0de94ae605683dd00a600aa95bc55b231108d61598234a56703b42818130a56319a4957c3eb08c14ab643e8854a547126c207529b8482008405c5299896a1c6437a528f87ea17042ee47ab86b21eaa8ccc1c5246945d63a28743035a06ac0258092a2d7171c6a991990ce1412622e848ca01718dc2df85dd201311b4803c83510dd40062fa85f300aa45d27fac2fd02120c8a7f8c8790cb93fbe1ca868d011a0a8a7f6c53922ad3f968728eff086a43b27f0cee5210a10d48434fdba0fa422432d90909f4f45ac4384fa580ea01e47ccc68b043a0a927cac53b0e55394e05a807b00f21b8c3878e529eef1c3c3944f71804208fa7a8c5311fcd3d0e29e872a91df01ec03c8d5300ea008c00b867f11dd3cee36a884109a13b5e42086d49dab1a0c3a44e538cee19e433d86b89c431aac36749019f4a3e640c38f2891e707540c648f1a5621faa477c411091923b643687e891bf0bc418848db8ae214ac7e448d98926235e353886125f523567d181871e41232613c82751ee122fe059807b00ee4aa445ac5a30ac522be7ad8277209122ae2e085de914f1bc419148a5889615121cec07b00ee15ac1ce485786220e7e3f68842873b12dc2b2406b873e01ac45f801f016604c405a83b710ae0e7445348a38c9a1c9a42bd29311ee1d6448a439d827a04dc1ce47ff9c760a923f9c87d0ff91c0643685dc80d701ac1cfc8df10ae236c1d088d481eb123c729406ba55e) (q (ReplayFast.packedGroup 6 0x44be50c876513f9197e32f838d0e6a13c42b98d1719c744bc3ac8ce2a25f2f8c3af8c8a8cbf0e3439a865f183a1bdc3a485731801197e1c682590492507c24d865e990f49743ac92e68cbf461c5ff865f0cc31984331c75d0ebe1d4c60246618cc21d643b28cc88cc330843ab8c028cbf0e3439a84471a2e11ec643865f0eb21d946548c99132612c407b86630a1e134c41f887d1cd619845fd85bd22c5198e4c48cc10b86198443d883d09a6144c622465fa82e12bc8978c0512c62fc42c3865f01ee151426988550a1e21f44c4866317f944be3ab896d17f203dc897465f907e20e443e88510cbe1d2c2a24c878a6a049c643542398321d94661541f8e6a3adc2b98d1726f3507c3af9378a83f2c943ac8ae8a62b009c18652df816e4b7a12bc08d072a15ec03d8d17268a507c12b830d262a508600e8228a83f023436688dca83b15cc68b541b8a625066388850ca82b05842a591a906d94d169a286cf057e4b7aa03c84110dd4d1616592de918b501c37c8997230e11a413992df016202dc15482c9057e0b2c0be830d004e00741f583dd023a01a42fc828b051211d469488ad118a25449408905116e4afc9a28779006e0602a03c30d27ff0fac1ee85f2a6a719341038271057e2742103c20703f217d296fc27100520c328d3c6ef0dc614328a3c1c901d205ea897d12f234e477a8a1c6490b8a370288dc64926a53b5e06d82ea9b831c3c3134cd78dee1cd437a92e90e260efa663c7e7062932861a689e8989f1a5434f8c4e984f14642918c26991300ac18384c189821bd2643c7110e561434379898b1b824ba2608c5c118224a3a640c4b10a96469c2684c098ea625b25f5c6d70e910a0e399856d05061ff61ca87fd0e922f7e37b8c1c8ffb1ff42b68bde8ffb01ec22c8beb011a0e542b687330492111c0ad817102da3024138802b057e0a9c10f849b22861bdc5ff8c5319020db43fe887d0cc217045fdcbfb0eb21d9465f4bfb981a1d5c5fd4c8199021d643af8bb699032e1c3ab8b7a98a74f5461bcc370eb22c62608c4150cc130260fc8e93054d2fae2b6817317bf451c2b04283850624845eecbdd17c61d545ef4bdd8eb21d8c6444921893613c627887590eca3202278cbd90eae2f8a1b3cc870eb22f72141c921281e265c2b68561098a1bbc37286dd095a470c22c8733049201ec2238c53282a0a0c9f98c09280a00ac0fc85f907de109c31882730e9232843ac8755178a2e0c5f583671822144c179874f09e132866508cd70ec62f2460a8cc722d1335e5da8c5719ae331e17991950b861c2476b4ca197de1d8c65046638b861a7c3314c09849209cc3a48c090ec61d645da8ca1199e0bcc97a85c119ae198438493fe9813331c3aa8b8317d6302417987050b82220c43d8660998f30348b48bef0b820bcc33092f510f630543848882980330043b18765198d300688d87570eaa300288dcc1f0ec23012141c45900f60a0ca02802b03f2501a141c7330ada265c22c82730e920a0c24d8473084e4b7c36786310c66446c3b28759193232fc6608ba72832311288dd41728361d5c5fd8bfd17821a7c20c83f52235506e6068bc922d23054a0cc5c1251e0bcc3849204a82f2fbc3ab8be6a5bf4b7c1275415a8224ff2a09c1f90bf1504624d8eb7986e2c643ac8ae086cf2e0c5e283671d6e4652985c83d09a94bf61fa9194962b1d8c3b28b1495cf2b843b08ae6a5eb109c3184c5397fe126c60bcc170eb24bd2626cc4d18a5305e9858c1697ff4bf45ff540788e617e297ec75925f92ffea038bfea81f15b4a06c5610dba1ccc747540b869a237aa04c51d0a2230d2a03c757183550162039403843e17e2a00cd751ace1d446be53ff910621ea9fed3fd0eaa1d8c57553fd96461d6457353fb838202e29fbcba70eb22dea9a5c75f17fd331e6638759180146b628e851f1891393607b84d7235a06326d4d34b09ad357e0ec818c98eb145c63a4d318eca2f8c671c75317c124864908e1a986f1d943ab8aea93a30b2c367499783fe0b1c13849958a3a147c2888c3692ef07040f6492188f215b422c8733049201ec223846904e60e340bb837d04ba1d2437b86f927ee00ac05d802d01b6036423980d5093e0a9c9f9820b00a2195c4cb89d11abe25dc4ca80850f0a4b24671818b1241338e6d88da91c6e33b24cacd3719c635246a88d311c9a06fc02b93fa92ef03dc4bb89950b82198443d886b0bc20fd448f4d5f9aea359c6738d7d1abe06fc02b82bd27f7126435f91ea932f36f47348eb31a9a38f468a8eb903720abc02b84990301265637c86f7258e265a4bbc6f90dee26544bb8641133d4fe663f875319014fde12c817501714fd6269834b0da60c429f9c2cb0d6d2c2628f851116114f9e28e851f15e54f5657493798ea62baa3d2c4930f49000e15780029aff02fc6bf4e0783a2381a0aec1bb02b94d860639378919302fc9b047ff8e7a1ffa3c4c0c10f1122be46488aea59b01b4966500b87e6402a938c05924e14ed606181dca47b031c91e4bb385562eca34ec0c50d392a163788a84a73701d49da53678d024e6a9acc0df26cd447601c9358a233447488c516b8e8a45aa960c1bd258141262b69048a5331bec94c51db83d2476a92cc0db24b149ae161926aa413036c9044e3f806e38fa44ac2b51129224e06388929123124c448488d891e) (ReplayFast.packedGroup 6 0x8aca0d906320d221044c384af09de13424aec97f0eb22572496c9390eb224b2546c837164125064a08759127520de2b7838f27c51c7e14188d305061c7c57280f70306111c41b8a8d152a01fc559875917fe301c2b483f710612ace66683f7106215a45ff4a8d85062d545468c6718de15a45714aa587d24aea41bc71d190d1c7e14188d30e3d20d65648757156d1ff65648a7715811c7e3fe80f704fe0a0c223883715661d5c56d87470ad215548bf82ff0e3e01fc41a8a508e3f1d5c38f8aa5041a1fa4436925107ea308a56dc2830ffa2acc3ac8837088e2b6c07b818315ee01fc41a883107e22f0a57bc759179e2b8e10688b105061cd44728d1708c200a400e83e9023a08ac2b08fb506e61d3c7d74ab3906e111c141827f0ffa03dc55987470aaa45fc17f8ae300fe20d45304ae398d62d5c10687e910da2a4c9284ab3906e111c14187fd01ee060c4588ab300fe20d441883f118952ace635820d08c200a400e83dd023a08ac7d88a9387ea309241bc283106e15a44df8757136520de14187fd088e2b6c54680f7030620dc3ac8a9307ee1d6445882830e6a2a6468b8461003a0fa41ee811d0ac23f441b9874f1f8d20de4588283151a03dc0c1836b0e6a2b2455f8d1707ee2a6c3b28ab908c200741f483dd023a1584a0d8fcf1fa2056c1b98ab309de3f1c1e58e4c906303dc2378831106e20f43d784d50fae12b40ad8560951b2aac3ac8a8c95b71d7c3a98a7ba39a2f5403f8c0d106b08341fb88348ffb0a0c46987fc8fe700a400e87f294ef170c34f865c8ffb0a0c0c1836b088e4de457185c115b60fdc53b807f08de20c4417886b10f2177432e86911c4e118420583eb1f163e3c3fe85ff0e962c7253bca7b0eb229da56dcaf70eb22b6a571cae30eb22c6a631c0db05c931869f7838f02e606b409981ae98bf1584605c6dd0e9109fe13f828318da338a604c91727712d56630875718dd2a965ab875716aa30245524b5795562d5c604c20d05e20c4a589cc630eae31c238fcc5f0eae31aa20acb1b0eae2c4a13fc28327de31b413f871f082a25ac2b7838f02e606b40f48660882b19843ac8569082a269238fc28318da234c9f78249088e321c330871f0ad210561c78173253909fe1418c6d11a609242238c0904fe2f4c60c8ae918162a642e083f71cd6083420a85e084ff0a0c6048c6d11a6092422388e5190e4de43ac8ac919a2083403f827f1cd531b69ef873508c20fa425285691a2e0de42b04c0983060a0c4698249088e1c7438f8c8691a74fb423080290fe70fac1ee9384879f10342fc4283871a1cd43f98283079e2c7c68b8555070a45fc378830505fe302446983be981302bc230801d07ba0244152916304512f7607b88f591ea2c863af8c08963f244c53a89698eb2283a489c75f0ea6284247fc86f10e21fb442088cb0625234e05882e108c20a8c00e809091971b4c26a487f819e024241ad3b9200e11ba1e7c3cf19c61bdc46584f08aa334c49fc43cf8fe60a0c1c68735079e1bdc68b88cb0aa215544698bff0492111c75b8bfb1cd621fc41a88ff1226264c3ac89629227111c1248bfb1cd621ec41e87e701ee244c325870f13121ca428793f4922703dc223824917f639ac43d87e704ba244c4b48a0513471d64a058b6292d3097412c82ff25d60ed466b491387d6175a47fc7650eae2f541fb846c879f0f3c37c88cb0cc123e6a11875d26950f3e3f98283079e1184013801d07ba047447c8ccb19be2c7c636899f07ee1d5c07b8d6b1196330a47cc75d0ea633146668b2118de26849c088ca879f09243f98283088e19842b488cb0dba15840ad93790e3e23941e788f5934a1d644b543cf879e302c73583f7110321fc41a846c879f03dc3ac8cd11cd60fdc43d88810fce20f43d784d5031a1b4c1e7831091cb2f4c3ac8c708e3f1d4c3af937917aa25b460683f701ee1704735887b10d620f42ee871f09ad234e32688d311520a0495785f491a7171432385f311a30f7423048cd8b8a191c2fa48cb8ad232da458c4c502ee1582454c24f0d9d1ff63258dc088ff1cd417f921e86d70f8c23042838ade05cca06418f831e1be423a8cb6831f063c3f98283071a1ff423f82a3054a0b849e8836a8ffb0e344d14283871a0e0436f86f1196e15cc23f847b0cc20a948b182828fe70e3439a856d12d10dae1b581cb061a463ca10436b82f63652141c381060a2f7411442578702072c0bd418f84ae1ccc2b687fd0506063c9ec89130eb223d20c7c8d3031e4d4c92e418f8506234c4588249031e0dac24d87f286d71d943ab88f8831f01bc03688a911a2232c73688810f5e20040c7836b07962332469c25700f60964a078175272922c6037806d11a622c447f88e50fae3a1c9f04cb78e6a3a3a646c70f0c6118ee31d8a5898231c5431840ab80f6138c27283dd01552fd62c28c8c97bb00741864bb587ba197e29d84e285070a0c12bc65f0af60e540468bb525be4c543fa81ad03d23004330935304ad2ed61ca857b0e6a1d2437b8c1d0af60e544d1c73512d31d2437b925c918b23143ac875317ed23165fc875f1971197e4628bdd118a197c124844727fa25a43b1875517f225b4a0a8b8692d3268c3ac8b8317ea50544b449a3934632dca0a8bb4918b197c4628c111241497624d866098234d143198249088e126c5fd8bff1822)))) (q (q (ReplayFast.packedGroup 6 0x2262b7883718c21a240444a7b896a29ea32fc04b011d02ae3438cb6812f02ac04b865f151e118a548c58317e92a3e2bb830d07d22ed232fc097096e15ac055865f176a118232fc097015611cc2b584b70cbd29de3ac8a7717f926ce10689b294f714b4a0c4a798c961abc315874b85821b3a055c0ab0e95268e65387571971266638b85d10de926462c38583192d25fe37786e512fd261e8bf8383059209aa4bfc23b0c6125962c38c9092bf1bc41c0495d86a6284249ec3dd1273014c20749338eca2642498c6830b8a191c2f947f38e2a1bd2141c28324a102ae92e8097096e15ac2b0866108c200a400e853901550d9e17f83b30701063e34187f2812f063c04b836709e124b637b873505fe1c4c37a446f88de09aa490c2ff071123fe3a3857502f645fa478c20d135522063af851517cd063e0c780970d0a118a417d1e5195111be2e59412831f025c1b3882f0dee063c237869710f71cd4961483198b21d5c621482f812e1d2e1b386608bbf0154208418f831e025c1b38bfe831f063c04b85df0fe60c322efc46f031e1d2c07b882f0eb21d5c24d8bfb0cc22a442e0820d16360c4c2ef82f10e262d12417c46f031e20bc3a5847509362fec4188adb041a261c57b887a90632a6c3b28ab8905f1d2c04b871d031e49743af8753088e11943f98a7a831f060c04b818f08c51d3e1a98a068e975044237471f8e221bd2237c09708c50d9e24d846284ff1b5c36d8626812f09fc1b380970d0e1a14478827f0e9e11bc04b827f088e1d2c2e0882f041a20c403f927d0e3d20c63428c5d0eb22f2a417c687155e1d64547474b8d0632143ac8bda88df025c343868511e209fc34193f1088e29e457a8aff127a2c0c57e807f0b82102c57683f308de3e3c417874b1fe11ff61248e6a84ff025c3428687088e23c43fe892d0d0a1d0c5728881106209fc637875917a120c634286830e86319c03f883107e2311a440c68715291ff622386d50ffa22044bf80970d0e1a14478868311fe26643ac896490af215c26b48ff91021b543fe80970d061d0c223807f10620fc447f8759178523fe04b87430daa1ff4440844700fe20c41f886831895220604b86870d0a23c44ae86d50ffa025c3428683110223fc106887b07ea1d643428bb891ff1d645e748818d0a1a0c635820d152621ee07b88ff24a11ff604b86870d0a23c436a87fd10f61d5c3a987590d0e2a644358a9090f7025c36a86870d0a23c43fe8a9b0d0e1d943af8ab9159221ae29e89888ffb1a141b586830d0e111c498886b0ffa24cc49089388ffb0fdc343844701ee257c3a987fd20120fdc2e086870bba18cc440887b14ee26da440c7e7107a135c26a850f0da61cbc1a583108ffb22043fe495f8d0e2b0c343844720162a8a435c6850d0e2aa45558a7710f621ac4af8a9c92631a143418687154e2afc4988abb01ee29dc43d883d0ea62af454f83f1232a135c26a8ab10a1e12b4a0c499380364c12490ca7710f621ac60448f18e8631849f246d593861d644ea41e78bf617d42038ea2812f079c4908096862b0bc4187428391da0c520f3c0970506079c36a899301130e3c2b68173106e158437786f3110e0e0c2fc847d035a02248cc47058de2221a36ac097093601ec39a80970ada22c40f386f908b2111c75b866117fe1d2407b864d11e21b543ab8705097a1c448e1872906ee0d2c37a85cb0b8a00ac5fe840714ee17ec43d820b198d1c163ab8bc10cc21934a0b89a1095e1c142898b4509a60bc441c88430ede1fb44d146d591e219843268eb701ee2a3460286610c9a505c4d084af23be2d44421884105e21c343f686d513470c4c2de820b0be923c6330864d1d6e2a343ac8765188a03dc64c89a1095e144c47889a2951b14d4388872693430d748e548a38e22228a0f3c0970ada26840f3899389361a5e4c9869712c5264e3ac87651325079e39a838f02e6317a044c08903ce06b24d0c09713422a32479c7ad11e52a3624d8bfe93430a0c04b94110ada26845468adb130e2b8c106849b01ee2c6c18982f116a21d5c5a249878eb21d944c3820d09361d943ac80f71566268a56dc5c101ee2b6c571820d24ba1c4c2ef849b16371fa4436925107ea2c6c3ab8bc08bbf0c54189834b0da61cac394850f0c66134ca0385de96371fa4436925115ef0fd45e44ae38e6a0d8c5718d1722d21d5c24d8a9095c7126c41a4adb8eb21d94560c49b14ad2ace3f4886d24a20fd46224a8d89362fea4d0c71d24b9261e24d8ab89307192c39449678de60e224afc637251d250632588d386ba1ca243cc2f1069a0c3a2f0c20d0b7e0bc41a68fa70bc11c7e23790070bc109fe1fb807f1061025e13f88370e3e025c3a7c9830eb2257a04bc28311a61c7c43c89410eb209fc41b82830e6a338c2788a8f17962f6c2b4846100fe083468b8029003a0fa404b822b0ac23d841b9874f1eb5250638f828304fe21e441b8c5d155e321403f820d190a31742308029003a0f7404b822b1eba0fcc617487996061d6456e471f84fe20dc38f8879125b26843ac896690f30a0c469828304fe20dc38f8941151a21e4496497f841a0fdc80493b890f3111c4ae897f0eb225942e0820d07ee4ee42308867005200741ee8879045641a43a5865c92ff25741b589a5133225b410683f70eca11849dc8993005200741f483dd10de) (q (ReplayFast.packedGroup 6 0x2c0658085210a3e2f0264bcc21179214845f14c9187860f1480d4c8796ea0ea459f4b3987460e8459c4c8581ca039c37a4c818d021cc43a44c73838e168a0a5c1ad029606ba638c57b1c31234e38988d298df15bc2af4c6d93aa32845084c6b85e60bc45984c678c9a198257fcaff140905760fa815c963b13142b04b1b96362c744e94c658aea1d225aad2b50f612c6e58d8b5497af2f2428d8bee96af2d5c38e834f13292b1e5dd851b17ad11de23b8748952f2b1c3ac8755152d2b1e56387631535178e38a8628861f178c1874c61a3f206aa62fc1730ac9317613d8ce498971d645924c43816202bc1df4c27a082417432d9054980f1284927463d8c8218f45104a3d895e28f2472c3f711c92ffe29e8726978b315c3ac8bc497cf31643ac8bc697cb3e348334bcf8eb227fa5e1c75914052d7e24e80b8962f15e4272465d8cba4ab42a44ab98e2a1bd44c1c5cf275523b602a840f110700a411346d38da6151a417cbf7069a2d7a044c0890cc11ff64288bda8a8b20343c0446d8e1e260a226c39f09a90a0e5e787e2819708344df408981122fec044846d162e46e43fe80cb17fe113475b89b30a8a15e41414545905e30045ff84f1081612c41fb844b24a2219c42885450afe025c1fb844b044a41923fed1b9162e11b437b8089071e1cd43fe85790e921a3c4768bff105e11342ce8eb70896025c1128883153b1d6452b488397ce3014478858720e91ff68dc8b1708da0e3c4768bff09e220bc22684b10896220c17f87130ffa143c99048838b823adc2268a9d0eb22f9c5a2858711052a7654e8c0488db1bdc044838f0e6a1d5c3b2846d0af21d2455c868f11da2fe45ea8bff1536112c8dc8aeb041a2f0c141ca8906960a0a5e1c7570eca2a6c575820d17f2505c2ce8581012e089483a4ab988da15e41c78735157111b63b28757162e13c423688ed162f0e3c39a857b157329dc60048ed819623b2557c7bf10be1632441c8831bd12a766548ab90b822d8c64c8b19041a0bc4259870d19ee21e2455c08b2731032e753838f0dee12f40b98711153a0bfc2b7859b0e6a1e749548be501620e3c37b84bd02e61c4454e856f255222ac230801d155e032a455c56f02e60e3c22c88ab15b5220e178870d11052a562968fc892831c3c4a042838a5a2a547e483ef01e60a0a54fc10f0a761392547c583153d29de3428d1691db05cc1c78a770de645fc4768a8e955f024c09981ac953b1cd493c8986951f15bc0b98c610ac529de0b9838f1d5a23b654785a29157042c04581ae90fb21e447688aa907b0fd441e44c78052131a41ec83d17b5215610683148ffb112c1fb938f190220fc0ad887d0ffa45fa382cdf9085d02263308089106e2abc1c7873517fe30042788a9d0ade1134258882f08961c140ad913b10aa21f453b8c810a1e301a53bcc0107de2f0c4988a768e0b46e4600864d0d060e3c58b8704980f262453b8a56905f2f343ac8c6488df0d345024089955e13c4237883701121d943ab846d97fe20bc5ea846d17912b8e16792c4934717cc02a82228aa31c24268c4af1e7511be557846f23721542237c46f0eba20dc8dc84d088df0e3c17c8173110e04341914089871e05cc58b856f01122a3c23789a30de60c142b28461003a0f740658133180e4e12237c46f15c5308e25f86f49813482c40b4bcf90a2151a41ec853107a4e3a571c1730e6a0e3c330856f153a022457182ff0e26261c5e7801b180e032c0a4872897eb1b9c39449a3a2fe46ac1c1446f8cc20d741c78173155e02242b7866105fe1c4c23785eb180e1cac0a589a28e0b1c145fa85f495c71a241c78705080e2b345714c07871e2a3c39a81ad22ea01d4058919f1b264fbc3ce4be5877e467a237d17f07060b24237408982e615bc0448562962735a442a4aab83f22af22fbc5c50bed268e1c78be491f30bc419648cd8d062332419c6830bf513464d18b1309621d5c3ae88f918b214741f88aab10661342589c75d16252fd602a8d0488db12c4225851d07e213442368833906620fa5f2cb17110e261c2fc801b0e86032a5edc4b10a8d032e0d581af0196024a237c46f04d62f4600d802908192f3e58b88870be92f2e37c85c524352f0e63283f118892b8e1c78b170d1217cc2fa83ff231e2b8a5dac3ff0bf12d5e1a98b3e96ab27041a889c2962f1bc42e5898696032d545ec4aed95da2bcc58b851d16012bb65ab93e70a462bb25abcaf10a422bea5aac52317752c8658d8b1d93ce0d345074b1b86a60d3c4ec4a8f81662a3a588c35313fd2bfe1a98a54959b02b4255499596022b741a88acc910322044ca8c2715fd2c2e56d83809607082413180b891032c2c4408b02961731cc63f851b18512c16213862a9607310c2898c9695ff31e428b8c2c95fb2bf4588858116152bf62c2858316092bde15f80cd05d12bd61c1838500f22b6a572c07700f20e12571c38f15b600ac0b7898695b70c14183802a9593172c1044ac3861a123255fc48d019e12aa55ec2bf04d52aee90681dc95671be476a4ab18df21cd418285cb0de92abe37c838f0e6a15e43a48683106e128a555cc711553112c2364aa78c921cb2551c6491eed2a7e2c28be4953b1a0c68b4a998dca136439347058be61c142fd4a95896a14b42714a93884e18b2547c0b703a6467a41bc6f90d1221ea1f5c3eb0be5) (ReplayFast.packedGroup 6 0x3d140c481851ea53d167a2818b1fb93e7e7cf8f2e9f5703547d4c427003a01a27d0cf331f42061c7d64f9d9f3a061c7d44f9f9f56061c7cf4f4f892e3d3aa20cf2d1e463cbc24b81f11e9f0f54218924e9e833d3c0c28f40a87f0064034543d94be274c10689bca877288c52f863f14e136ae06a8daa8f7b00e413d87bd22393dc67b880b8a87300cc030543785a21adaa1ac7b70fbd50ce011840ea86300bc040542f8a8205ea9b9d37305b150b629c85ba9d6b3ad4456542b81b6129aa14c6030ecd509e1ec848f083950960178060a84702bc253541f81da04c2a0cc0192831506e17a8368a2db17a48b647c783e609d43e347cb9e4e3c843e58f24a833009c20754178052009c1848ba2a82b01c4155827523d9504e34585f2a82307442d0540f8b8a19242fa41ff83fe0b1c11f540d87c610baa05ce67083a501e006801313e54c5633e9314a80b126435453f988ba39729fac2cf04894fc607b88de82d301540b4822aa2db01541154bf597ea0c743a2916ca7df0bec0158101063d4fb61c58322a7cf0c743a285f4a7cb173c212862ca7c71ccc2b78d16a7c316340b3923910b90f3e2f98dc108e60f3a9ecc74709c945b68b68728a793015440451a9a352151a43ccaf501d200aa383c70710f14ee62a18feaa763181430090ea80830ab49e4401587ae010400a53ab8a0a13fc93d482980ae20a29cdc203048522ce03c8075053a22ca9c7c03101be0614061816722d201829c2c49525c54e0e06a938183a602e29b3c079058e02e29b0c48f07b2106a9a9c0df036a059a6dac43f08d636d29a5c5a903724ed29a2c0e926d11e660188798a64303542d884a4a62f033c23c8091003a117a98ac5c70ce54bae2b593b0a5cf031403052df87362daa96dc49703e2493a745c5791d154b0e06181db259601823b7c2f30edd4aee77286051ded257e742826112bd3a163408e84a55f08a411392ad87220bdc1ac831ea53b00dc9b0521b8e22486a747c67b1d1d31c60468c7099530e4c6544c5f8ade317a54fc579153d4a3e34694049d771a2475d527d83a64e6a93cc38d26cd4476060911ca09319fc8244e3f817e38fa832c56920c92c162b78b04a2771a2c89d4fb587163ed28d2c56b23494946389835d1e852cde15e8b3691b301cc46c4ab5855a2ad2927c60516964b5a916c7c50ef6242400282308d57126c3558460a08b4114044521b8a621c9a908c6cd0ca9483607b9180a3f70e443a451e580a610328efc539276d473605b86b6a35701d403d848c9e1f01dc03d8564998f44647878cc71e35303e6078de896af2d5c5a8834f15d52b3e5678adf069e2d0a567c35306a22b3a592cb6f18420d3459240c98192024a8cfc5c9080217ca8cacca318b2144c6454c919922431c1e6903080070304001518f8bf617d42e4840c96af0d441a98ad2932b2d5c4ca5175a45a021a8b4d2390eed188631086f4879f1a0c2e39001079d458e25b84bb0fe911962328086a277172c10b85f4a14b081c13850a382e203fc0d74c8f86061fd24c8c991191e329a5dbcbb71841308e38c8c22a0eb043c0f485390b76069c07884e492d325744b490698ea62572833c59520ca065c2dd4ac7958e14542908bbca0cb16548e15057a0b63dfc13c90aaa0ab014411149a3920a268c45b50458e6a0e3c6324fed821e3fb2821c401097213a2747c6ab0ce5130638a84c0879f3a3c1e74f6980ee01e48bf48af915e428c7b4827b2085202603d8808a083074c1c1500b8d763db605b85a29ebf3d7c8528f7304f241327afcf5f04ea09ec7b64f5f9ebe09dc8224a7d87460e8453e48b5a54e22d2804c0ad016a0b92803c4610b92400258ec0371be12c160b88b1c8bc7178c5824ff58e924c5c0d64ff1857e0b143394fd1a5a612927e7d0571efa09ec85e4d958b8e17d46ca8fc780aa17ca710c6830c8e38824ddd2d31b45268e8fd89bb04ee240a0fdc6f103f6268a7dac2f9063d3ec605884a49f5f02bc2524e5f804a397a5ccc1ad036201dc7c680e325b6014c043880987ba00aa291c523171a14845cc45238a3e148a1e7c9f70d06171c6e0801b00520f3a352c6a5101620227d3c2c904e13e3e32d82509f1b00a401292111cf339e40434f7787d2117a7b0c04d23053d7629c84ea9eb729d43af8a109e2705141a44ed5859a0902756c19503320562753c2d10d753a8e7f983c71fc52dce5b883f116e52ede5db839b16dd3a3e2e3868313ee19dc0fc8dc0998f10cc7894ba18ade13140b884610ac923e65808aed06a6331a43cc879174223e20b6c16d0ac12e1638b8c0f0de92ce659c8b8496530e845944e6d93fa0d4c4e24d9393d227ec1cd8a1099ef364c9c189d8971333dc5004b119622271a291c523171139ae863906104ea42b2726c0ed0de937a638c84c09b8319dc3568268820b04140154d958b8e19dc99685f485f70bec17e802a981f0c046ca4ab7809e303a550caa1156e14745564d95860600aa6c9c3a3075227aa6b4c2cf048134c60ac8d0582520d8267bc35313912e165c283a9169d323e2c28c8e99af05c42b24cd19fea0c8c17d802a95ff2bfc4e5495d93aa257453a4ccd8eae2812665c1b1035e078c3fa4cc795da28e457f851d1445331677c8ce51ef932a6086832499431bcc1a44b2d87420e8c59648f987460d3447c4b0196022f1c5f0851d1805))) (q (ReplayFast.packedGroup 6 0x247c50a4a5ba9a6296c59b8e7f1cde10dc21d8e770286340a59bca5b29a62cdc37c86fb05c61a1c20584851ce604949d34e738df21d0437d82a52996177a59bc6f70dfa0d8458d94cf1c92391c21d91c719f9296ea6986db0dae1bdc37e82e10d8e296c1b08b1b1c8e34c48a8801b1fad296e75094d30df21b6c37b86870d8e2cdc14294c7299a19cc7088e8312c239cc32d8a5b0c8229b259bd4c929a62cdc68181291cb12cde17088c31cea534c0978e5912c234ec7398b3705c2230c1718dba966f3a8422182e1118639d436394d305c609cc59b8e83025e396259bc02f017a01b402b88c31cea06cc37c86fb092653540c0879508d2202c20584a51cee396c2d88e7b166e1d44a5f54d5857a396c6df8e629d435324a6986f90db61d0437d82e10d0e09cc73f8d15299e102c69894c70d8e015c23484730036005c01680551a9a3ae475086711cea0a9405e849304e206cc0c083b5057a39a2a69d4d3088210d474894cf087e3aac17084fd024a109c0118e74a9a7534c68a94c91d2210c40a18eaaa9a71bdc37e843329a60d8458d8e49299233f2a69c8c305c2049473a54d188f20daaa67c6f70dfa0d8458d8e54a99b531c9228d031cfe110c27e8e76a99700a400e87fea9930b841718069003a005c73a8127084d531e0278d30a4830adc92054c5870e072c1c054c383ca16ea2a7c1cd0a9e05f2a60c1fb044952fe5308637144952f6534875914112cc61d083a316612e765ce87270b6252baa5dc759199952e652b876514212f3e5e78a3aa9671d5c49454af97de394e3b28757142122fe2d088bf01712fbe54e8a04973b1b8c72994af296207448d7497ba96625ea594c3a316512e6e5ac8b9b07362f8a5aecb9d16ba0e6c5f748f1938623c450354b78eb2281aa5ac75913b152ce3ac895aa96319ec7f886ad0d9d52be38886e522e2168c7d781cd27f152b6800840a8a9b11ec2a692cea957006ca3a54a986b23e126a2c07b00f23512a53d48b016a1aea94bc689294d3e8694b8fa0a94f15dc20191aaa94b005c0108228a9471c3c39351458d1a45127ebc23f0c513e8e37386f10c4d3e5e1d1833091ab23547cb4f4d9e9a3f5c0c48fa2918722ec3ac88c2a93b454c03a801700f2008414e949d04513e7e03c807705fe0e1a768ced11f3d527603a80790d165272a50c0b3077d527e03a8079115d52761c682a2a9373c842ed8f2ca933168ca4bc5690ac952560c381dca9270514393515380f201dc1c59152a92302d435b89890d75079e34481e6a7cf1b8c37393e6a91f00a40138308a91b1a242f9535d8aee100c9ae8eba860f009c13083071aa60e1c0bb845ea91701e403d8d52a8071a2c2049402a9130a940668090a90f172c10b8ebaa90b0dfc37a546392e63ed40289462938b14644e254818dee1bf4a3fc12916354c7e67683cd19f1221698f8884961329141a98a0095f31bdc37d86fd16122be25eecbdd0dee1982a3dd2430c51372e3668dca97bb2f7437b86fb19c52f76a3d89c503d21bdc5ee547b8dfa1bdc9bc4b0996122c1a4e2c50f01e627140ac86f70dfa51ec1b04a518df21bec20549b393662942a3dc1290dee29143af8a0095db030c03049c5a8f62bb44e284cf238e36c473f84cf01e61cfc37c87410dee1cf437e924528fe195c0d891c70d9a3754a408d3aa907062c48b547ba8f605046d6547b938a050472a947b041603cc39f86f90e821bdc39e86fd248a195c0d88141290634d2a40c18b2901520e0c586cd29030a9c48b547f8dfa1be4023822903f208943a0873d248a255c151547da466212aa3dc0d524ce05046e754798d9a195aa3bc6fb146551d60148410a8e7126c2055471889e4d82a37c479019e129a902d2050bb951b6156823098f31e0c93b4aed8dee1bec37e899502522bb463c546b890a102aa34c44f00c912a62d384a8a8cf14943ae8526a35b033c2428e56932b265451c4cbd83ca16642dd4aef812e157a576c6fb158e1bf457683530a422be2576c6fb0dfa2b1c1a98aee95431bf437b86fb15da1be4550820d190646b465e52a98e7e1be436d86fb0e7a01e400b802300ea01ec05692a90cee104456184a49a631be437d8bf2946b1abc31449c58dee2714a338a450a42285a4e2c50f146a51a4290851f1a6228d437e891f938a03dc48f4d3181e634c450c54698dee143c51a86fd13a603dc49380f31446147452a8d3183d21cfc3a086f70dfa06c49228d30946b1be437b86fb146a28e43208a14a8cf1bec517465d88961972a32c6810b9a19caa31c26104ce089a9e9d3f527a61b3aa30c4f912c1517e1f485570619348600d8d20a8bb1a2c2fa545b8aee100c2714c0f981e00aa9cfc45d273d41060e69040a8b312f47bb545780ae031415587bea8ab1d0c3a281aca8a700a4010801b071e2c2a9b9d37326ed514637d87330ad61d22a27c5690aea05ea064c04301910a1e14382e6a89b39e41ee8086a89304dc7e451a191b615c4295919380a6138a7ecd193095e4682452c4b311493a3e2e68e8e9e8351247a081891fb12ec613d80c1247e1f745d8544b8af213a2720c07905963902a24c18b1e813cfe0c581851e7d328686b86032105305637e831f0e761bd25bfc6e519412d2660a8b7f07522d22a23c2cd047d4fae24b93eaa88b0b2c13854438aee13aa7eec0d90b753d4e29b87269e8b) (q (ReplayFast.packedGroup 6 0x180415692351e4a07d494f8d0f0f9248ec13a880b0eea3c84351865906d611cc7968e3724ce3af2693c1bf03763cd42ad8f1c9a4707ac2d14d1f8b66168a623c0671d7930961c79398980f2ebc75e81431e6610c45dbd1c71e592ebe0e7843917533ccc5bec4fb270d2d9e0a081451d7a10e47994b4b83ea2d2c5b2d2d71e5d2d2e0fa82bb046217f45a4c429168f00748a74b3591861afc79382c31ce92cce30283d5092e108a149c293156d2a6e2728e8b236d24067a0890095172d245d7839b16cd2a0e5b28c0d07362ea2540ca81168e0ea45be4a8187460e845994a7f96920e8c1d08b3494fb29f453f8a8307522a6a53eca7d15020e6c5454b4596722eda59bcb4507522dea584c19b0e9129461c694c4938b2f844b580f715d1247e28586f485c7024414e416d8ade05b2097c36504a9047e171811f025d0b8e0a082e314a204ec6d642e385c6294437b86fd028604ec48f8d59138a36e2171c2e31b492be6213801d22bd27164e28afe94a3047c528812f825e2cda528c6f70dfa04d40a08a511ac604bc58d4a5183aa050c48f81410dee1bf45288aff0dee1bf43ab895c938b1bdc37d8bdd138a144451c4a519d2a393a48fc73f0b760744a3b45db803a10a208fc6fd0dee047c1b0812f824a51da08fc91f023e01d417182e10791047e097811f0bb63a8473645db8df21bec366849b1caa102c9438e46823f047c6d680c3025e247c1428e0b03e600cc13989090eee1eec10985db14a22be22edc5db090a391a57cce470bb7176c3668e54823f247c02e811f0dee1bec37e8af914b60564a40853e95f31bf437b8b1b15f21bdc37d81290a7d2be60c186fd0dee04bc58d891f050a00cc02e86df05c23ab41c3812502522be46dc8de1077a398a57cc6f71c0a2c2457c491f9d421a1c3a0812f04160a9408f86fb0dfa0b8c1708273123e04cc5a5811d00a6301c05e8889284a1dd4612926d0d9a347c0c38dbd188e36c268fcd8f188e366a65ac49910c9309605e806d00ae1b343638c25188e36f475c8e69030e0af40db93a71b3621940e684991d65311e37c9286984b01b472d8e831b6206dc15e818710ca363c24c815f1cf5301e37c8d3b0d9a4a1c6a64b4b80661cfc3a08183035a22246918b4b1a6e378409b8d349697072c1be83bc923f3a843438741025e082c1528057023e1b7c17182e104e6247c68d86c700da02f444494251afa060c3ba8b4b1ab236646ba8499184a35540de8865057a359c0e29217180e07b2612cd9924da50045124b4b830601b40c38d5524da359c0db82bd10ca398424c8d7126d235d248fcea10dee1bf41398e6d123e0d8409286870e8204bc10582a500f23a4a48fcd351112060c48f488b80aa104a097c88b16960a043438e73025d162e05e8f58825f1be437e8b4b294a222c09782e11d42162c61286c71aa212647228d48984b3a842c5809d025e2d2c4458281299609cc6128f59111211a40c184610d8e36646238ea509323a72623c49308d63a0a2c5c88b16960a04a6586f90dfa5294097873f0db61b7417086870b161b1c3398c471a860c3473a81c1038e1582623c6c71aa20a0434386db0ce634b437c86fd294a0b8432d8e751aa21cfc36e81c1038a071c68f85611a6e35243a885431969162e13980bd1eb2222c5a582810df21bf4a52805705c2162c6968d3b0d8e01c401a8d51056e01843ba8865036639d22c5c46911162d2c14094cb025e047c13986bd184a1184623846b1c221b1c741865b056e00bc036805700c222243ba8183256a203441188651b3209449208e7b0026162c4484c478df61bf444481832776247c6b84c2585021b6c34386c70ce52d2e445812f0e820b8c1708687054a01e41e44a5b8096047248fc6fb0dfa247a445c88b05260a146e38075025e1b6c17082d50d0e09cc6e586c71fae296c3398de5056e30946eb84971695309614982851b8e01d439f86df0e821b74612488b85260a146e38075025e1cfc36d86df0e821b7417082d50d0e09cc04d809d1b961b1c52d86731bca222c5a58c259cea5344722926b038253146ed855f1bbe37449c88d82969737543638de51bc61b6c36b86bd1bae189c1ea91fd0bfe370c40b881d04824a844308e4503de4c643538ddf06c61d4490b8dd091171be437d946a825f0b8409780c3017a36849878d228f4b014c08e412f9fae1b3452d86c70db61b5c17086870d7a222c2fe86290c4e51dc39f86f90db61b7c3a086fd025e109c4b08029003a19c498282291bca37546ed87a5050a09c4693848d20820ed42358ddf1ba21d44612412f969604bc97f4b4b9baa1e9409781fe8f4b379437c86db0e821bec1528dc70ce60adca688ddb07ae196c6238c2b07ee1e92445c6cd14b61b1c170888b250609046f18de5005210a46eb85ff1439222e7eb86cd14b61b1c1708dc3261e0a04a6584291bee39fca678eb91c02387c748832707aa125c4458605169537de6fb8a1c9b87378c6f28dc30c0228727ebc6f90df63f5c20554778df21d0437e82e30d0e3a4c9d38075294a0a927ebc6cd14b61a1c1398469090a39cc1408f591a4d39b637e8e6d0dee288a750c6cd14b5047e00f82e305c2047c05c4e9597ba381637b8e0528ee145452a4e058dee1bec2888519147137de6fb86010c063a526fbce050bfe37da59bc6f70dfa0d8458d8cfc923f) (ReplayFast.packedGroup 6 0x31478f813b1d793ab615582752479363e1588eac91c703149bb43ad9e5a454479742e9818a0f0c1579373075a09cc13a8f2506c6238a095c12b1d7a04946c7412b8256070c78f80c300ae074479a81c91e3a073c79581b3015e02dc48487750efa4b2495a9253024a08fc0ff81ef03ee3c9479087cd06762254793849904e60ba43638f38825702dc0598d1d1a3600cc01a8f211e5a07dc120823f0e2e0cfc0958dc69b1f02bc05b8d8e9f7313bc9c2859110be206a7acc4970932124c7978f3528c23cc27a0cdc51e4d3ab635f82de9d4b015c15d86011aaf27cc696c865000a4d1a412c8c3017248d415482cd05863c947918f2703ea209411880c50f92202c6ab865b1a5a3cc2750c1d3270d3a760e781309d070f5c2294e7385823712736c2c5266539a62208e5b88520f6c7964e4d81a23832412c8c30c02209479c4e41878e0782705c36502d5381603881f525e526b614e8275135937de0db821386823caa07ac0f501aa3af207ac1f30416188c79786111e6e17f405d80330876018407a87750eee3cc495a80db0f763c9c13a9207042619646a1949a9bcb0d0409880eb1c9936f60f982b304612076155881c99d313b40984bafa27244c479785fd0c22108421d8f36913352642d2444fa4ce3c82117c6170851028606980b8801710e42d88f328003226479a844f09de3ccc09f8f1f03720514794923b046a0c9c02b80bb00023cac1a08f2301422194005822e814302bc6f040018372200c11a8121064e015c05d80af078a000459780db1e4d000603780a100023c741d692c306c6060c0bc48999e6a113c2778f33028a3ca409f8f1f247608d402b80bb0832036c79383cd11323cac45c8b2e889f3cd411a80570176113c5d78b6701b23ca406d8f1f19d23c9c0dc8f3100e649cc59782ad1b7a3caa5d7d233046a02ec20d8baf001a001c794806106720cdc9648f2324e23caa227cf3510b648cc2d381eb1e3e06e42c68541089e106c9b083d51e6237468a58f2c889f07ac78f81b900ae02ec21a8b671e5a3ca406d914b09423c9c798807324e6113c59782b10bfa3cac6808f3899d3208c42d8235175e10d421d8f2d1e6e0f7406d914b08e6128c3618f270a82118435e8f390cb2164c1588f2b0d460d043028f22975f04a406c8f1f01b63c9c1e68bbc889f0d2c0ea805d02b202ec0578d1d1a363c9c2278f2f09fa10b4213802707ca04c490f8b9f067e0ab4791444f83aa017479383cd0696056402b80730176123c1ec8e29089e3cb479b8ab50eea1dec919923b0f6e108c20e84ed165e3cac44c91f91e3a2ebc0da8f350b56078244cc327068222647918fb904652cbe0db82af10c92ad679381d500ba0d2c0ac80bb01624e849bb802d000a3c846b885ef25e63c8c0fb92af047d113e21d841d089e019a3c7c3c5036e01c415a87bf244e4cfc0c18b2f075a3c741b18178867701c415a9288846b049419383331d7a3794799878f046a3cbc24784971ba23cc479c8f2300f60b3c05c4235825210b41998de506763ccc75e809d024a0c9c11a8f39092612647988f3500f633a4722823d1e4508d62fe8e410c46183c7928f231e6e08d42218ab49bcb0ccc75e809d015204a40928b9f1e5e12549c38f34973f0c9c68e8d1b1cb210b42138f2d0bfa1c5c6fc8035067e2e7c791433382860cca674c12919d23cd46fb8de51e5d37de02e8129024a0c9c6fb9387067537de09f80d91ba23cca6f2c12912c133a624a89611e5d22661a08f23068a0cf40948125027e050c9c38f1f1d7a3cd444c849509223cbc4b08f3091333cd40dc80c31bc20c9c68e8d1b1aaa22642fe8f310e0a33a47974de1855a0acc79393cb1e49226603981b90186016493992fb0eea480444c4ce985a20c9c03d80b901b63c9c1568d550bfa180c9ad8f36866704a468e8d1b02760ccc795833d068a376c797849719d20b4479c478f81b2035419dc159066e3cac199cf1f02523ccc19980db01aa3c9c0ac83c706ba283c500851b13f90cce0948125064e3ccc68e8d1b0f1e3af40ac833906760ccc7918dd11e5e376e6fc84269ba302740548439091e125c7988f3900f602e41658f2503ea08bc55ad20f00cd1e3e78f81290242049419380a702823ca41e28fa91e5e123c24a84971e623cd479c807b01720b3c16582c51e463c9479381f5156a1e3c0c193691e39371e5d192249b87347468d937712123c8401681f7006a00ac5d18f2c9b7b0d047914db181621ae26d0c3cd03c1366e0a18f329a7704fc7994ce9892a34ec79a4bb7a5c62eda599d2691e41207613a8ce926311f6e5998605103a480497042dd8cb60aac038920704ea1f4c950880b0fb64cac92083a505b9363e97b80689327264c0344d83a3ae3c826bec0590f2a27cc3b8801308ad35d603893429ae306cc5bec1b916fa3cd26acd22d0f6e076c0c18d5506523cac6ac807100de3c9478e8d6781d249b26acc86513e61dd400293a09aab08cc44f923b00024d1a6a8c605092e4a1491f841d00264b5a6a1c47311a1263e06381b9131d34ee2478f3100f64e0a69bc4731e59343e34286ce949b156c8c3498f8d7e1804156898f00e201bc0058f251e3a343c118837d059209cc3e4826d10161964351498f855a01644f992fb271a47ac0f781f510c23c841398f250d46263c2388a4d0cb20dec4c34d2d8d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c00280b91bd21e543b883d90d7601640028d1d1a36196422b8541242e1bd4335815ca42f14242d251eb83d6189c0748f1d00de02a40dd83031e46016401380eb01da007c00280b91bd21e543b887df0f460e6406e80251a3a346c79a91eb1e62150c96083651e4a186c33586590dea115c1ec8f2f0a1610ba8f5cf1d1e9e3e3e18684610ada15827a7c0590cb219b40aec15d1e4937a668e8d1b1bd23cd424a84911e5e3cc448fc42f1e9e247a6f4c0051a3a346c6e88f2f1bd2123c7984de98d72127c25092b10dea14242d14dd18a0e10ba3efc02701d603b40f580e91e3a06ec03780a906063c8c02c86270f7e007c00280b90fbe1f141cc802501b239d478f8f27078e0b7c35e8dd11e5e123c79886b90bfa4a7c792866d0c35374668e8d1b0c8737ec2144627803e00149de41eb803e00149de81ea8c4304fc78f41eb9e7207ac09183031e4603a478e806f03761884013842f1e5e181431393a31e51189e1818f230c0a01640748f1d00de02a40dd928925924a140a08b670c863af2310c499092e124c79a8f2f1e62141ca0641eb9e720c0c791805901d2009c2fe86270e2a18840f58497084e3cba0f5c6590bfa3ce478e81bb00de02a497d87bf10c21e8c3db86a90ea23cd40dd80dd003e001405c85a50b4615042d381eb02d63c7c1d081e08c4303a478e81bb07320c0c79180eb0152009431046278bfa3ce40748f1d03760e641818f2301da03ac05480251a3a346c37a85cd0c43186c7928d75004e126424b8f350c3b34bc797461b84e24ba41354303824247aa143c61d0c4a1bd2054c2a9004a3e3c11f80a91e723e3c68e8d1b06060a1c076861a850f3e3c1548025048102a63108f8f0552009434882b705623c9479380a9048238cc33d828681533e3c1548025047e188415b8f250cde0ac479382bd1e561a446f48f2f1f1e02a404d82a9004a347468d830306861bd426282410bfa189c6e886c51d7937467148dd09bd33e3c90b8213060618847c780271a3a346c15e82b51e723c94311866b1bd210ba90bcf8f055247ae012823e8c433e3c1548025047e3e3c3108f39057a084a310cf8f0552007c0128005017218841388f2505560ad47938f2b048203d4790834125fd188600f82a91f1e009c00c80251a3a346c56d80ed0482186e30d86209f1f3c8c0028de09e9f19a493a48638052347468d8863060226646dec503084d218e2e885fd0d22009401080051a3a346c09892b309da141c38a80db1cea3cd493d9173040618a416184991e4a3c8479186cd1e5612ac0df87510b4e36f42c888630f9125fe180897f1331163e15f858e9b3b17f46ce4deb800a0b14050801722bd36ae5d48f348d8b04ec78f80db17523cd40dc80051b563d0479c849900d200747078f2d24d23c8436685fd0d8a3c8c0f882bb1e9e3cbc73a89ef084e0b0c2d384ed04623cac3e287511bd53d3e7a78d9a8d8b1b343624f41858a02e2752c7c92476207c3ba841d000e01926ecc2b71f1d3676302928b1e452ea60028ba901aa2d1c797800524d23c846ce8f271c1e36ac79680b924860f5421882c51e464b6c79c4d9da38e2d1c797813b1e3e3cb421881411e520f344fe4b47968e34ba65ac00505520ac40508f268c870184003841c825717f435c400582563cdc0028ebd015e471c9338f2d2936190c4198a1b087a366a321c0051d7a02bc034801d0032499c0958f37238e526c79680b30956508c0f38a1b14ba10f4321853d1e6504ae0028ebd02763c7c0958f23267a3c9c15680c703a23cd40978cb500de072478e412f892a04bc7974cb5800a3af49348f2102563c8c02c81b325f648040958f23039e3cac0a08f2906524d42002c0051bb11aae01a924c825f12642488f390d563cc2002c0051e6e02dc0978f408d570f8c9d4412f83863c7c06181c91e3a01bc0e88f35000a3cdc0d980af078e04bc0f085a7095604ac79182b900b206cc35e86c311263ce465a87d8825f070c78f80c303923c7403781d11e6a04ac79182b900b206cc3d987b10f6e4a84432922d23d612542fe8f39025e3cba2c7c2812411001600280c303863c7a0e2c6c709550016355812b1e4606cc0028f2f0c0610eca0582b91bb100166ce8f3100e604ac79181d11e6a1aac0d980b31a3a346c7528f39242e3ccc0e2935726ee24247968f21005a001472c83db22a21c5427b85fd0c321bd44f992f315b60acc79392571e490716039812b1e4601640d980af0eea1dec964885b24e61edc93882ad1e563c9c0e281cb0d8e3c7c78e84ab0a86169c0f087590b1d485e0958f2303a23cd42218067259249c46ecc1cf1e5536761f1812b1e46074431980b71a3a346c8c5896122f617f46ce8f2d006a1104030877524764a7c7928dd9230e49d425e8175241f49ec1384dd98b9a19b43144d9d92c2462c1f180af08e63ebc253836b11b64cbc2e694ac8d5702bc8f58f3903a23cd424a84911e5e3cc41f18d9d0882462c79684731f5e1aac2534d9da3d63ce404e81d11e6a12547978d9d1bb147ae24c91ea9b3b48ec11680a902563c8c90785fd253e08c479281ef001e06cc05b81c903a23c7479a84911e620f8c3368271061a0d8c6ce520fa56a073c795812f23d7074479a412f815204ac791857f09223cc41f1940d03923c7493a93a50cb23c940fa812ea27311cc7d74fd7818e) (ReplayFast.packedGroup 6 0x4ac94f4645855a3f5c32246699fae0aa416882cb059e3cac7928f2306520f0c3f08645a47e48ec3ee877505b209d479092690c3b3af4033859f887e10e47968f2f06ab0f6c9d4433b8d8612ac2538f271fae00142d885b91e6a3c7c09781b90c3a3c8c02c859f0bfa0d5416882cb1e563c941948b8b06750d5635a83550171187600282cf0c224a6a2cfcfd7000a3814792842f80f24f721e0cf37058a37121d2c4a70ae612aa1aad48b11de14dc327420f9d7a3f5c793809d058a0b0415f8f391e463c94300929f041e3cbc21d8ea4841f3af47eb8f2705823c8c1628f390c020afc792929f24761dd43e488770f8a1fdc1618f2b01863c7c09e813f1e523ccc194872108860d54322806506161764107802d006a3c841148f2d10c64542181c3d9092648cc20e86051e4617f49b084ed00b6203495a8073003e00141818f25111a196c2a083a51e4e0b0412081ef04aa0d8c1b283af8fea3c721d2c0051fae219459781bf03763c7c79a8f1d228e07a42cf430387b2124c9198d9d08390b7e21d91fc83d700149b38f250efa494c3ba882300ae230c05c9243059e0b347938f391e563f5c35f84931cc2363c1d2924082d716a4720415d864e33ac795412d8c0a02a673394070845007e05480dd004e347468d80e901d603b478e806f02ba007c0968f39058a0b4416582cf1e4e3cac7928f231fae0d9402c830302d63cbc6e88f35123e3cc49608491246105ae0ae812d1e720b1479382cf1e4603a478e82d11e560b2c79283651fae007c054816b0fc20ca479481411d7a2d9c09e80671e3e1dd43be83c71006494c1d782de82d705740968f39059e3c8c02c80e91e3a0b4479582cb1e4a0d940fa82c51e4e3f5c00f806f0152037401387c1247e4a8491c928904aa05ac247865903d50c0e0ae812d1e720b3c79182cb1e4a07d41628f271fae0b4479580e91e3a03b407580a91a3a346c2fe8dfb1e5e382c3c88230825b05740968f27057e0b047928f2306061f041e085fd253d0f0618187c102ba04b479382c11e460afc79281f516ca009c214430381d23c740ae812d1e4e0b0c79582bf1e4a0d941608f2303ea007c05480dd004e4a8491c825502d6196432d81eb8a820c34798412d81da03ac01380251a3a346c0f58f2306063cbc143842f025a090a181c0e91e3a05740f58f23059a3cac1638f2506ca3f5c1818ebd092e03ac1c483c11e520f0c4f54457a29a3cd21e0c0e91e3a007c03780a9004a0ce412185fd16ce24da181c15d016250fa0f5cfd7003e05740748f1d00de009c0f58f3509320c0c75e83c11e5e36147eb80b1271a113a1e0cfd70c0a4e345994303803e01640748f1d00de02a497d920106063cbc69692d68607009c091842683d7009c0f584970c3907ae02c8fd7003e05740748f1d00de03b407580a9004e4bec90081eb1e56007c02c80e91e3a01bc0549289004e34bc79786051aa24e8c5b38f2883d702c41648f2503ea2d2c96b8ebd03d63cba00fc15d016203a478e80ed01d602a4013801f0132029c0de81b503763cd478f8f2b1b2204ec1668f391d7a3c8c0f58f2f27d610e469d41eb800a347468d88250a0e3cdc8bb842e82bb007c00280b9180e19a479781eb1e72009c0ae84991a5e3cd20aec0e91e3a06d43348f2f004e36141818f2300b203a478e806f0152007c00280b901764bec43087bf0f4619a479784571e6207ac79c815d1e5603b407580dd004e347468d889f1aea0c9c79283c106c605ac2a0830d0cb219bc35186f5166a142c79b8613085d19a622b8f3103d63ce400f8005017202ec0ae8f2b06063c8c02c80e91e3a01bc07680a901ba009c302849701b23c7c0da87bf25f61f7c44f8e6713e61e8c4308f351f1e0c9c009865908461aa42c3936e88af07ac79c8493003e001405c80bb02ba3cac1818f2300b203a478e806f0152037422b8f2f0cd204b428383c11e6a0d8c0de9231258119a622b8f2f03d63ce42498447003e001405c80bb02ba3cac1818f2301d23c7407680a901ba009c21785fd0f2a226479a445783d63ce41818f230c0a35f20f5c01f000a02e405d815d1e560c0c791805901d23c7403780ed01d602a40138d1d1a363d3c32c86691e6247ac0f58de90dea19ac1df8f25064e04b40fa87e10f8248fc95093ad251209540b1845683d700140ae81eb1e5547ae68d8d1d000a03ac076815d1e563d3c3348f310bfa37ec6be8f2e8cd319a40f586f49e9f007c00280b902ba3cac07680eb004e347468d8ea70d6e17f46fd8f2f1afa3cc424f84609afb007c00280b90176057479583031e4603a478e80a901ba123c3ca8f350fbe06d4603c0d91e3d1f7e603940a8f2b016403781bd113e1efc19387a307820d8c96044578cb2173422b842f07b23cba313c337188507ae1a283be82bb1f7c3d181eb0c4e03a478e81bb07320c0c791806f01da03ac0548025000a347468d815d0bfa37ec7978e0b1e4a186c3ca86590cda3cd479884950a8635f2705c1bb0152037401381f506ca35d494f816b091e1f042a08f3125420c3432c82548f2b186c335866d0dea1c54a4c921682bb007c00280b90fbe1e8c0f5862701d23c740dd839906063c8c07680eb01ba009c0128de902ba3cc47a7861b061a3c942a08e0a82bb009c0f591eb1ba23cbc31380e91e3a01bc05481bb06063c8c02c80eb01da)) (q (ReplayFast.packedGroup 6 0xcd478f8fd7008e3af441482131a4e115a113c41d059e3ce424b82c7059a3cac15480b5041e3f5c0238ebd0bfa1854306823d0472089c79883a71c523cb21d3c44f1d1e350a113cf39092e3c9403882d5008e3af4223865b0cf2279450f84351e5a089c18bcf21053a09d44dc42279fae011c75e8057003e347468d80550bde371c18b8229044e0be4794827313ea0f0c1d391ec862f01542f783171b8d107600288c301710e96155864e841f3c9c002820f1e6e10742c78f23274e3c940fa86cd00823ce41d282eb05ce0b0c1398f2b253e1f043e292a110be376444a8f311e3a2584276918b1e72182ca32922b149a15042c98f348b1f0b0430b929a883b083c79b86cd083a1b04791441d841e3cdc3668f2f008e3af420e8f31089e3cb421a8f2f041e3cdc366841d1e62113c79683d50082163c79c444f88e6129a20ecf2f041e010479c84971e6e1b341d280471d7a0f6422780c31e3e187420e881725420bac17382bf04e63c940fa8dd88b1f125c92792db03ea3c842c78f248c3b011c75e8439095616e4799444f80e6083c0208f3905763cbc24b8f370d9a0e940238ebd003e00143b3843909563ccc00585b91e6a3c7c0dc889f01520c9c67443c1857e0baa1d6c2bf26210e961d68f230bfa083c79b8e6d1e721814797918b0d9a49648a882e7074a3862107c8c30782083c46180050c023d0479c420f8cd23ce44618633008e3af4002844f075a3c8c31593a701723c9410782c300e24a7c795923f24761dd403380471d7a11042218f2d1e664f6c7ac92711e69113e461844f07830f0479145ad84060902227c6691e72230c0238ebd000a0aec9d380b91e4a083c94f923b0eea113c79784970665113e0238ebd1cd2011c623433388761d9a023c0470cd63c9a023c0d50c3a17f42278f2f008e3ce42d68f37118604ec78f801f000a3f5c8e380b91e5a0aa416782cb05a210cc1ea8f231e4a3cac03881f5253e06dc4f987c9103e107c27683328d3b3794795461d81aa113c79785ad1e6e18747918603008e3ce4461813b1e3e00143358f2701720b4479583c7141119ae0238f390cd3230c00293308c3b011c79c88c3000a0b3c30e444f81aa011c79c8deb1e4e230c09d8f1f000a02e415482cf05960b447918f251e5607d45a485fd046248fc3ee87cd089d011e2d68f37008e17f42ff8b491e5d193e13a82da8bb7176c03440a185624a22023c5ad1e6e011c79791c71e5a10cc8e380d50b5a3cdc933949b143617dc50e4047918600140238f2301423c9c06992428143011c79180a1168e3cd2050c5ad1e6e1afc4618cb502763c7c00280a11e560b3430ec0d50171028624c875111261a9c41187d8808f16b479b88c3196a04ec78f8b471e6a06e40508f2b0c3a3c9c7eb86bf008e224a30ecb471e6a0284795875102763c7c0dc8499118632d400280d3274e3c9494f87c50f92217c40586a7280a1af432d84ab1e62169c6fe8960814312642d68f37118604ec78f8005131e3c9c16180a0808f0164461801f0fba1f6491f8e6104624b8479881ef1e420f8c023802a86670ccc09845ad9b3618cc0208f390b5a03540a08f2917523cd424c861d24d23c84276813b1e3e00142d4864f0cd23c9c32287b90f62494c42d8ead0b223c943a892351e5519a636285db22bd193e09d8f1f0b5a05047948ba91e6a16a431980411e72126430e84ed1e5e453c0248f2d25c610c440d87b7109e19142948f270e3a1b1490846459fae368230ec13b1e3e06e46d545ad82823ca47d58f2f003e0014098833302863ccc09d8f1f17523cd40dc85a909de16b47938fd7079a07843da9285176d16b631980411e7249a47908e0f1ce651022cfc1b91e3d084e0df8212878300149484335866a3c9c06d83ad800a230c921433584920b54792833906823cac7938f29064e3f5c02b801f000a08d43c7424781624754790877d24a61dd495a82471e560ce48988f2501b21f3478f4247816247547908005066a091c89881ef103a3c921abcfd71965057621c843f075904be2e385f8825700cc7eb80610eea4ad400282b1240e4fac79293671e450106095864f0c8a3cdc3078f2f0bfa0d5c06a8ebd07823c9c361812b027a187479182ad1e3e3f5c2cf8067245a01043ba87b7014e04bc91d85ad1e6a08cc1e3815c8c9f0d5c79b86c31b610d5e09583570c8b051479943579e6e04ac1e08f2702823af409e8f1f1fae1b0c2cf80670ef61edc1ab45ad8b5a07821abcfd7000a12ac45e85a701720b4479581b71c810cee06c86c30f3d04ae79483c11e4e3cdc3618005067602b405880d901aa3c7c75e861d1e4619141ab8f250c9e2df415683cd1fae04ac79680351a7904ae1568fd7064e374c79081f9003e0154404802b1e620f6c797848f02563552327cf271e523c7c75e8f23055a015c1e68fd7003e001470381311e6a14d409781b926aa35621abc3c11e4e3ca479b833b01b23c7c06a8ebd0d8618747918645055a015c1e68fd7003e00140388357064e381c0988f350a6a04bc0dc9415249a356479080350bfa3cb42f7864e86af0f0479383cd0fc21a743e287f70eb60d5a322c33b01b203540ac461d8162191219dcf291e4e1b0c002833b1e6619a405c80791e4a187479186458c221ae230ecf291e6619a47eb86c30cd648ec3228775079a3c7c09d861c8cd7) (q (ReplayFast.packedGroup 6 0x1a34253415d88962c4c452412d8a5e3f22095c0f72606135a07ac6fd23f502a634585f88143074c2d1409f8d02098433b406788ba36ba023c2d124c5010606380a0803f007c8538279209d007e13d8277208d004e1eb9246801b19fc719400b85f24fb2003c0b1047d00160fb8dc68003001c06d800100163cbc27e8f331e4e001479182ad008e3af400380bb002600340ae87b70bfa48b2009c0471d7a3c9c1ab87b5001b00040058f2f0a0e3cd427e8f331e4e001c05d80d91e3e06e42d4864503c23ca41e386271e55002e79380051e460ab400084ed003e1dd4919923b001a002c1188013083d003600f87751e4e001479182ad000213b40238ebd08723ccc00584fb001a3cd200fc0471d7a3c9c0028f23000213b400380bb003e3cd427d8f330872019a00fc2ad000e125400f81b9180d007e00380bb0151001600080070162347468d8129000a3cbc281850b258900160008129000e02ec05880471d7a00143ba93771b05001600081291e4e13b400380bb0162011c75e9233000a2d9c8eb93611e423cc49bb82470bfa10849e184971e5a3ce46a180f50cda3c92002d233000204a479384ed008e3af40028f35092a007c15882ab1e722ebc792401f800e02c400685fd0489003624a9233000e02ec0238ebd00ae108c00680d90b3e2192002c007008e007c06c8e068003001c05d80b1015a011c75e801f000a347468d8131046a0104797812b1e4e027c791834106720d1c19f8f2b1e52370c3ba8803000204b479081f71b8e3cb471485fd23a904b61938007008e3af400282e91bee348c78f409f80823cbc005812b1e4e0ab40238ebd00823cbc00f8005026208d41938007017638a43b382331aaa0ccc7968b672476027c79b80d91e521dd455a8f1e8257036c0034041803e001409880070176011c75e8d1d1a36036c5cf8f27084e10b46f082af0b9e1c5c34e8f22800f04b40038f2f041e04ac79182ad008e3af47eb8057000a058c02088c301720b2c792807102d64a246ba92c90bfa38dc72d416b82c6001c7978005118602e416881ea82c7001c79780471d7a083c7eb81630bfa4544796803502d62e3c413416b800e3cbc0b185fd08520f4c216816b1e623ce4002822703d648d4792865b04263cdc096801f1a3a346c44884530a8211a425384a50d92141c79a81b9037a3c7c78e915b032e05ea0b1c16b1e623ce40038f2f000a089c0f592351e4a196c0958f2303ea04b410782ad003e4a7c3e087c925424eb440582550d460d8c35e84a708d211542a08163075d089e0b58f3100e6089c107812b1e460ab47eb816b1e6201cc0238ebd00ae04b40038f2f0bfa45443558f2c844f04b4107812b1e460ab40238ebd1fae015c6ab421382d63cc40398f39000e3cbc096820f02563c8c15680471d7a3f5c02b80050d7e18044128f2b03d62364730889f07461f646c741eb9e5600140df81b71e6a3c7c2838d1e82d704ac00280071e5e497c10782d51e7205ac16983e300f6007c68e8d1b12c245ec281927b005600b40b58f2b000e3cbc4b0812d041e3f5c0958f23055a141c79a8751037e011c75e8057118249320b5c0071e5e0f8c0238ebd041e04ac7918005246a3c94213918b0bfa0e9c94f8f2d247600d43ba92e7087e13f4799412d814e001c79780471d7a083c0958f231fae007c0028235026213f42838f331e6a12642488f391e620104461925f0886019c6c382cb06ae1dd47958f250f6a48ec3f083291e5204f40b58f1e800f007c002812d014e001c2768235026104b60958f230016011c75e820f055a04b47eb876708723ccc6b88620825b04ac791800b041e0ab40238ebd1fae007c002800709da04c41938d54801718140054007825a123c24a8f31000e3cd2096c20f02563c8c1568fd7015302a4096800b8c06010479c4007808e3af4002925f000e10d40058d370949001e107812b1e460ab40238ebd1fae4fac79c80410596180c792929f0f9248ec40f8775083e001c973412b883a0b1c79282cf1e72083c7eb80471d7a04ac79b86bf03d63c8467983a50cb2196c3ee8f312592350c71b8f2c83d7083c20e82cf1e7204ac79b86bf008e3af41668f2b058e3c941548fd7003e346c0fb81eb27923cb42208e371442089c3be821324a6224c16d8f1f04e609344f68e172392025c99790451b31089e5108e8f231628742ff8f2e8427011c75e8d431e5a110450f41eb83ee083c0238ebd083a0b1c79282cf1e720aa405a801f1e62196c0f58e371e5a015401583db07c23cbc33c843b143d04ae20e82c71e4a0b3c79c820f1a3a346c0958f2f0c2e4c34214918b07ce3cc433c865b04264f3c19f8c2284273c9416a8316825710741638f2500e20b3479582cf1e720aa41078fd7008e3af402b8497042604ac7988d4307ba11cc8a58659262a103c693805525f63c843e89206825710741638f25059e3ce432d8213044e125c1668f2b016a083c7eb82d5008e3af402b801f06063c843e582dd02560f1c35e861d1e3d0c0e0fb80550bde4f3c015865304520f841ef871305ee0d6c60a4213883a0b3c79c82cd1e560aa41078fd7008e3af47968035086a084c7988303278d084e0238ebd1e5a10d4113841d058e3c9410782d504264f3c4d68f208427011c75e8f2d086a00d420e82cf1e72125c1638f2500e20b3479582a9041e) (ReplayFast.packedGroup 6 0x3c6477c8543105d0e9629987d91fce0abc0dd874700d616ec0ad812b072209cc099813b0b12452c1d28b1b1df24384946930121cd0e96299806b1fce056c09587410e76142c22a86f107ce0e922c4d0ef224e3c5c3e3882f0b121efa22ac74729863f741c88455163643ba22ac74508a91f66299874700d61da609e85ba88ab497c1f1918704b619cc3588428875704f47f3876880d714cc1c883ab00d63f9c22a8769a8fe3df222ac5330fb216cc03583950722491422a4599818e0b64a1a81e088ab05640918a5a80d70eac2d9859900de1f6429985a702560e541c88a8900ae01ac22a8f571f5a4c5c1478299052a296c8d69039202e403c80d80dd206a07cc019876911c511562d385330b3216cc1d58a8900d60e340948137077200047e5828f05320a547dd8fb308aa3ef2035c12b072a0e3406f80310252141c03583b916ca06140618b570f6a1ecc964923900c220643d48f87220646b421a90fc8f532d043d4896c96cb01bc81b903103763d5c02b8395262e0a3c14c8295235a033c05c82a92072405c807901b206a0f5c24781f3018a37325abc1b5030a4ed2544ca890a6616cc1d58b5701be0e343d9923916ca0614094814107723b1c782828f1b2e3b9a544c5a70a6616cc1d58b5716ca06d40c281dd018e05045444b6582823b6a544cec7052a3bba1d5c5b30fb214cc2d3812b072a0e441c6827315120eac0c381b51afe00dc0178b57826e050476743ab80fa16cc037815b0a66341432783b9206206ec09b8fa11f5a037c01b81410a0e3b6c81b8057017a222404084350f021e0c81a822d2296059481c8b41091e25b41d5932a966b46443d24a8987223f9c1c6839504e604a409183b915121f1c5ab8b3520612d5e0c388f4951340940c381b51afe00b401b811d1f851f66299839507220e343a3827311b61f6436993af0b6646b40949449026a2a2458d8ffb204a3df40c38cc4966b1d4c59c47a9875225123d3c0bd1a651b4e25a91ce831b06343d487a70fce2144369831082570e340958395166904ae0958660969702fc0424b478736506a5a0c3a10736252a59ace1b20c92cce1a59292964b2f341f88bc09627256c28e896282570e341c883950a6a3f9c1a58747162620945928eb7199a2f246028be3170e25b428e812b18020fd44518bfa964b1d643b28a56830303040c04b138b2a2a0a15cc34b1fcd0ad615c82b520f92c3e09b8a8886270e7c1894a839c36470a540ca8115052c0e1d08b6a95ef1b9c36f86ed0de6483a075c0eb1d392b3e0bf8564956b264465c488d8206044c0154823836a22323ecc5710fb119ae3358822949b06d49c7441d806a1072514c07128ad289e2ba9066800706ec0014a13891e3b023fbc5710fed20fe36d883e838b036c0e249f5850a2bda4c9c0d3132527ce06d8da2934747fc4d149ed83fa45b24f5c0bd2849279638a93e4935b13bc9c24999830a4d4a4c7c56b1d3524de33e8da6923f12d48d048ff839247d2477c7310dc21ba4359862d0e66461ca1b808691b315c47ae48d7860a2c0a45ec67b1b81229638792f4913f1cec5cc48998aea41d2320c56911fd0c0618089988c77190431d489587b60f942744893986230fc2c28c3a905f2b3c4178b0e912301448dd488d817e525243fc277286121de0e5923490c7156c1864861859619b4738484da0ca1292425c1bf0ea2235a41fc6e30de21ba43824829859a0912322c645054d209e2968825a8922a22411c089103f1a3443d481d8e1e450c4249141059e475a40bc0af0b45202e11d82088fef14dc27247f3a4a204c2380c70125f91f86a0f8d8909c91f7e29c8e8a8fb314e43ec47dd8d1a32da3ecd3d711b51c06380883e84570154a3a822a8f9b03dc0c647cb997205844d247c98f92335434f8cda8f931a5434c8cd28f8f2d5c59247c599b233843498cde8f8315b4344845907fe12323dfc06d00ae02f47ef47b986b24fbc08891bc8f472f8c07b896c8f3f19dc33882cb0d711e562bb84e28f2301c496c478f8b722e423b3ce5f27751c862e287f28d8b099c10446c18c9a1aae34185f48d530d7c94946a7a0fa0d9484146a38bd6194234ec31d0dce1caa335c67f10f519a603386ef27f1193e1ae92928c8b08941148687266d188654683608c3b0b440e9861d0c420ef40b98ceb02521692310cec9035918762b78575277d0c3e179830e825f171c0338689025e4124026828b195d185630893f482ff05e40bf81cd0abd004e24980128b3f167c3058a288c1b00940148bd103ce1042305ca270b3e0fc450d459f9426289a2c9c0f71b510276292884b109a48cc3da841b014e02740ee458f892a16a4277841b28fa149222bc39b07522f2222ac0c7078e108e1b287c6883f12442d4858c883b10fc9a592cb15d90ebe06f8798874f124492543a5a316140c28386f50b9a3e3a1adce2326c10d5e1278ea707010d1e1c8821d19a10d06071817a867f012c43f433580960242199c6fd05f639e437a4317965a2d02181c99119910ba62cb816c85bb19fc76542d5890e34a2163c57714ed09d6326867b1d0201546d342558e624632126c6ad0171091e1c882fb064508d617b835902220c82119c747197908c686d90ab06ca3ffa113d34f0701084e23c8462841f01ec92d401f803e3dd47b182751edd07ae17f8c8e82d71be499141638d0e)))) (q (q (ReplayFast.packedGroup 6 0x1ac147893300720db4095828f00d60bd41c8838d05722e9457f8747073e0f2c079812c8797329c0b091810fc61fac3fc87ad16d60f2c8e0439f994e058407b920d0fc61fac3fc87ad0b110ae63b2806a851f01ac3b2812b00720e541c6806b05ea09cc5248747104e27c44918a3302c213b425880f716660a3c90681d70fc61fac42887f90f5a21042a5854716061f5c26a849108d600ec5a5859110b61e02035c2f506da00e40958395071a1d1c3a2806b16f62fc44b18c0302c2209c5ec82b91666483215cc0f709621f8c3f588510f5a21042a587d709aa111c03e83ef091a2c92035c12b140616340358747104e00e4278406b85ea0db401c839507220e3413982b90d2e1d1c07b91b11072210c42887af073e01ac8b3439f82c247042d58bda85730bd401c8395071a143c28e82b91fce0d2c5898b7102c20a3c90685a90ffa1f8a15cc4c900722c02035c64f0a6a0ae44a6806b08aa0e7c8d842f580720e4417a8ae707220bd401c8b14882b188439442f5807204ac1c88395071a0bd420a84230eca24fa211c391072a0e3409582f5082a00e4211876515ad108e1c88395071a04ac17a841500720584211441595be24ec0b08ad485eb00e4095839105ea272c61b844915bd0bd617a803902560e441c687470d62209c20a87a315c22b5c32e8b0c8f471d9456f8ad915ba147441e46b18c9a2a3232ecafb0962151c42c8801168e193c568458d807219822c4cb031abe3322096c12d18fd15264c48c008893160c57544238eca2c321f0cff11dad0db601c866286d344749329294869f2ca45ca42f580720e4462942118f7608420c6c017286501ae079894d15aa03dc0968b7480730e541c8806b007206343af80f311b64de43ac8c8b01ee26920c6c18d00d60f841cd82f5007204ac1ca839106d2312c1a683110fc61fe41a7941a86d31d7c035418d80d604a401c87590ebe2dba01cc12900d600e4287812b072a0e441c6874706da112459d8f5106962d844a58ad302c20da48c0818d0fd623cc2dd436981e6236c211418d8afe2b4c179894b16c205847a8834b230206343f187f907960da2224c36d00d604ac1ca839107c2275417a8f51069624a4527816125be1fec3f38311241a03cc46d8a3a87c30db41c689fa874b090494582c105390db63ac806b86da16243a380390a1e01ac412812916410db639d838d00d616241f0858d0e8e0e5409580390a1e209446d80f30da61d1413983110fc61fe41d2836d12d611245fb436d86221fac3d687e30ff221443a9896d17f247040b081d506da16ec124857f229615242a386770da2306c32d865d183a126c5ea458d85de0bc41799299164d1126610816116d604a459c43e18e8e00e4287806b104a112403580390a1e1d1c4128c1d0072143c36988db123e0f840708e9f254516261c887470072143c035882527a90a0e3a0873b119a17142008233990a2242035c0390a1e1d1c119806b0ed23d42035cce3007208cc28787470b760a0c035428f82c248348ce87cc80d70e341c88395025600e4119858d0a1e1d1c2dd8273051e01ac0be81d5025204cc8f885890a422dc456c8b3d08ae058407b8f9a8b331ac471945898b1230822c6c50f0e8e16ec1418bf70a422efa141c13d1ea108ce01c82330c9e325c119864f02562314119864f050612c467142838466193c67182830466193c2bf8395072223d43a98c1d02c2271424d8547178e2f4c42983f126150a3e4b5852112b50a0e119864f051d08ce095838d0afe00e42878395072209cc2cc82330506253456a8b7916ea115407b84b10fd6210426a87551706126c5b94283923a16345658b43167e03dc0b084b1050646022c6c9ff0752280c14cc16109621632147c2730ea6459a119c34b1fce20bc4ca8233051e12c40b0854710b2200497282988b332d444b68b8715d62fe45f187a3096205842a388530fce237c1a58fe70f8d16368d4941a8b13459c4b58ae917ee2f845a781610f9a3a1c9724455964e4fc456a4449919e23da211cad3129603dc5ac43ab80aa17bc5f943a5a2ce1d4c5c3434f8eb21f2a14cc753169d0a3e4a2893b069e25aa119cb2715aa0d3c8b3403d8f52112201cc38d02560e54035817d0a660e4401e80391fce51fc7fd403982520e34095839500d605f401e853304660a547a582911fd200e42d382730772400c09e8fe3036e35fc09b8fa0846704a4299838d02560e54035817d007a3fcc2d383b9200608cc7fd828f027a3a8a147c273055e0a3c09e8fe284670d2c119428f836e1662119cfe707220e34095839502fa2c6c7fd406b8a6608ca01ec53307221d1c03585bb007a04a409e8fe7051e2c6c85e428f8a661d1c03585bb027a3f9c09d81290266056c14a839104e62c6c9468cc4807b0e348f885330e8e01ac2dd85a7025613b41ca839104e60e9498b828f05320eac2768129026604f409d8fe7007a43bc78b90b320e60f0c0628422807b0abc0dd845500ae03142c490f31fa642d483b83c303e600f22c4c06f0a86124455743aba21a442c85681bd0a8612442c6885f145204ec78243a58a661d1c03585bb02b609cc1d28f87026604ec47d8ce51e090e96299874700d616ec0ad812b072a0e441c6827307561f647f38129074a04cc09d84550b1243cc94685430f52254a2c4c82f0a8633940c48fd288ab) (q (ReplayFast.packedGroup 6 0x2ba436c8a1c95d314e49db8159097607940984ae7880623ca17dc3ff05f52b8e400914903cd1026204885f871e15e2204c57503d2043c630411985f60c7206bc85f01ae1f7a083c119020e3a7a084c90d0d16467c89d85fb0812042256cc42b07ca138a499c0bd15b120be39a89328c6b18d441746b18a621ac243fc0bd10fd1836010860c83cf20040f34a67804e2e8244fc739113d20062e48a668f9b01bc3e6433d86f62002075c33d01d50f3e34183ce95c30ab45d84adf80ae493256ec73519112b6601d8db495af06f49f048d78042235a40ec64910392b5621d94288c1711a4305460d8036183220fc1b9083d2b4e0638b2e95a312547dc4a9ba2c62a6a15dc2bb27d52b2e06c83c8802b01cc00a487995ca21e2563c67d1b292b165728b0a80d71b940354ab9a20e3c2421a90fe8f9302d43e44515957230e428a8c2e9573146c2908c7a95632a4474e49b38d1226ca548c0e102b1151e5488546951f05d42b24a8b9d260a045284a89812e158a53fca7f151518b636f862c820b04141914a7d8726041417d831e90971264425485781ee215a274c68d08a910de21b8f0282a3033c8d6809109d205443ca457d890215f2189c2f3062529c62b48ace82d70e540b54a6787fe5232424c5c510920f6c5494a5d88065232524cc6f1c352886262855e943b471c0ac491f8d16247a1a3d133143504260848346943722348ef4a03894236ea3a5d0171eae09dc80d4241848235a43a549f19f5e46fa0fdc6f103f526ce20191b328b507ee0fd85f4932b160466047b984321ee24c9c5690e911d3e3a789cc92e31d9450445478a8e329231dc02904d118d631d86350c76286a4b7d339134525b619b8158876b1c74834411b87660ed405c4109823604221fec577080a139427183fd111910162bb84b92266223420284ea8b9f17442e7496b8b4607342b245cf8dde173c44684e492cb047c9764963a32613924afc7430d9d0426084802a89a7082c9774313895e03dc18984d292b70e344af4959897e2ae2369c94b17cd14ae29586d292a7224c2c185871865252e3a9875f179106b6046857b035903d62b980f488af252c4b7434f869e2cf41a7845716e10d3e1a7839b16522d4a114c2a322e60134114462b9bb618aa4a6d13309c924ee08a94a88eb728843ad8a2291330bac14e47df872a24ea066c29f054a0334175406b8dde1bcc03545798af222643ef810f0a7207a43fc85bb009e121407888c4929725e428a8970928b192c49240f58d1a03d2418c4af0e1216fc79d475d90621d7c3ae8bc0927f013c677493b8d1a023415246358c6a2872263c025098d1eb63b18bba825f1be43d686e5025d1eb69fc81751d6211742b6867b0936127c3fe824d04ca19d21e0d1370abd04be33e89332916171c1e087ad025d24ce1c793068f5b019c203826706ea1eb2472cc2d11ca31221e0c56d100d045e1fe8794820b045c08240d781ae0f02491c3d507f1247e10e82a68e030fd42df870091f715a412a48f38ad644fa46acf530a6e1b949db48cf8a82117a465c54102cd23160d58fa5034d22fe465831090bf0e54046885b8d1a0a9a42cc65710a71944387872a90a3414c81f860520b9210e133917e907b12dc4c5482f9446297c31b8a668c5b1bc437386ed0de618b45718fa290030b2457b47fd893e22fa3fdc689080615dc9af47f98af213aa36cc0d102aa383427546ab8df21cd45588c888c4b1a0c326853b22dd188e37d8c8509b622422fbc5cb03ee17d22a5c2f30fca4bbc447820b0b7a1aaa003c13b000d08be68784a4800f001c21380d50c4608bc03480170286141c09392430d9e1d0c34285bb09490d4e4d989ca859b0b3446a428792ba26441438353151d0e7e03b93fa859b3d340c581851e79000e0c38002850f2bf42a58b0c803f01148a74007884e04a4003400b9efe062c814400793261fec922822f24d207fc31285f70282109c3fc863d003e0a74a6786d9000e08fc02280b7059a140c143800b02863f14871913d21ea133c4d7400b803e0a745908b1b001632a47098a7d215e40147e690c9073e3e223fdd2491cf11fe629a8a4a8c7b50ec31e92c714b91faea2c89608c4b4544024822f24d20f6c3ec86251a62109c25a852f0fd6040c3fc8203118600aa3fcd24928991fae3ec8fc9266a1d0c8a0840e8fb31044206868922811f5e5638bed0a262f823e6c06d00e63d222abc5571eed1f2e4d2898d0b0e26123e4c0b322a60ef23e3c38d07011f16038806d00e63daa3dfc57109d51eee89984e88f5f308c60744e7911a139a3d6c7330dea131626284c300550d4648d892706a224723d4c391063d1e8e53889bd05ae283a3cfc4190a26440a358c5691ea216543b4465d8b321e7a30bd3bb0f4a17e22edc35d0e263e52245c48b1cad16ae20c8ed08b2307d415982508b1b26648b4836c8b131a042ea825f0ce5089e11383888a9f036c562422f845e185c01485db0162090201ec03d0f5225622a5cb190b0e2c1a2a3c965197d13562c185811871115637d8cfa8893025c4c74007800e01a2065c0cb13a9104e0248412884743e49d8908e879700047dd82771f790e7e01b80c104ee037c0c48d4e86db00c49d042f580e20aac94442b98f921f12147c261262904b607893af0a9e1392095c08d0d1a2b0a035cddb0c6100e61ca803906da) (ReplayFast.packedGroup 6 0x2b1456d82d11781141628284ff22e50a6e0268fa51ec20a6c8ac4c1d8e221cb260dc60f0859145628a91949833030417a49fd8eb227f256ac0c5055a2b5255ac50723f111de2a38ab488eb11d423b4c15816e02bc1754a4399ee364a4bdc33112f517464d88a0105ae290a104c0290ba208249f988a498271cd41dc8087088e22745d38062981f2e0c1618e16967f006459f4c0d95e2281a2b3cfaf02f2168c2b34b8b971605ec4c34b01a6922c02605cf7b1d8610d47bc4c039f823b3421a8fbe83eb421c24a908c80b301640fa4bf18e2619825f6d23724460a8a5f0cdc51fdd1e465e38be11806304c5f68bf118411d3e1c8821d1b910ace3a78a5e83eb07d4159879097132e245224c078ada11cc45a4b11962228e2602d28b1daa0e025fec4e3080222325ddd13b0056087c0f34a338dde500c89947018e0224569288b1e91ef15d408784031eb923a641e834123bd1fee0478019009a079a2e5c7fb0b962972380c7010cc10f3e2e383ce918f10b489047fb900222343fd470186961c048e58c008e031c045fd483f907e33fc2f947c98af61a247fa41a98af606a21d0d15311d224546e488f70f920e441d08bbb118d1c0658f92510e012506539875914191c06389834b0bb630044a087290c9e18cc7298a3314a628fc3808a18942f144428e8a16971b1d6464c4af193fe0fd44fe49758eca0d4a189c97518662bc45c68313185128c65188a3a97f3160c523445b88b631c22a8c5130aa12fde0268cae97e3147438184190b0a3f625f5c9611cb2123259eccaf16792d865b08cde940701e403a82a2932312844c88a0297c7005c5c74bdb816e1aea3efc25f0fbd2f6633f857b0e620e3c6058bd297af2f344484bd58dc22faa5e9c45d18bd2ede5db8e88979b00a4a1047d1a20e181484c45918fa216425e0c26117051ab63569394977f009c0bd46c5860a1b125ddd009293d2e5601c8396932319ec05b82c9172904bea45812e897f1bdc25f46c58baa1b12123c391048d042610e8108923f0e4448f45d38ba6264208bc4b9022d0f3e36183ce850f0a1c57f4283850624c2097c731025d1ff624d87fc90970af442546d9828e1b625dbc4351ced0bce17882f313ad2ed622f809e9763471c0a684ea954b523c5524baf80ee01ec2b14a21901228825d4c5c70cfa4b3c33b444d8aae19c2083c6ef020e512a07bc0f7089a4fc2442c8850f4d2e9e18b834f083229fa5d2c747054d2e8638a8adc96e305640e18130901709745b8439386b23722082c3930de217242e58104847708ec4058b7f024a48da5cfc7ef065d2e6ea588c62913301e403a80ad016a22625cccacd226514be297913c95cf15b40d44111820204440154a3d896228f214cc58105311eee57387ba825715ec09548e596de2392556c0d912ed01fe5568c5b00fe2602000cf451f3a00023afc7530ebe2f5a5cac24d0ce52e3e011841123552cc65988d44966f4f648de4b318dde3c3a1cdc39b16622cda15dcedb203640f48099037206a49bc21a82ba971702dc13581ca970b39c45c1c381077e072e1c081cb22fd2da660c83a316d12ae65c18ab8875300a41d44b8397063c0421d90fa970711042198f02842308443bb4b7d8eb22ff25bdc1c30fc12de60e893c096ef40bc86283cd21ad16ae01e834f062e16ac53f4b6584ee42a25aec4c50ac11c7e76c8b65203d12fe25f871e965b4454884843b1e1522f630085ff21290fb637286e307d90e6e5d38c0507362d8a1d4c5d311790c5e5ae831707522cb45bb4b7598261d6466c4b71a9120a7a5b7cb6f16e2320a5b9c76318192cae5cd8c8707420e8c5954b7187e20fd46344b6f87e60fd462d4b258ac22c942b34b6b8ec61d6462b4b67a21642b432d9110900f1cc440349938e66264a5b2c435204122f633d88bd0ce12d866618585193d2ad698d8caa9323116c6d7430393220c0c55a858119452d6614e82a70d02483a59cc67f16712d5e3888728946328cc2c18a3096a717bc3294b4f827214325a5c4250c5928ae1b58e8f231506464de819114552d1e858911f0cb644925a1c0db0d96129a4a9d12912a642da5a0c2c125892c5675f84391da1220e02a888292b3331c88c8f0d16291306260895900552cfe013841096271a0c2e585f88cf319e43474b0b962643d2561cb0b15852cf62bb848c96772cec300860321d92cee84385ff21212ce635c867284d30b2c1344b33a002354a597c05308211e267ea90b720763c6c7c9909f21a607d40c58b190f1125c64b88a5296531d4c5114b27a07e3d9413c907c964b11d42304aaba17642e421a8ee89107220c20849538cb644b2449c281155513564a9889309aa311258cc031005e0002585cc511615078606181e0962b44647884b139eaa3bf2586c40309452c0658090e09617313c62b4b07a1da424430190f896072c0c61a8c2b0a223102581cb032812144c6494b0398ea31f2580cef9086a439a561cc4d18a91eee9ae9297080615dc3449043158601343dd9487195d2bf690f8afb93062e12204d1b508112ba694b935d1d76040c0898e9e85f70e44123890d043a459418e811105f51a3603c8075015a02d417582a28647236c5744247843a1a3419182470de22ed2123c21d121a0c8c12386f1251d2bde1dc808695d7491470782a6880b4a5ca43840528b52ba62b8853909d6))) (q (ReplayFast.packedGroup 6 0x6a40dc84fb211906a60c09087092e036c83f82b101aa3b940678f65005e01b405d8ade8303396427e8e591c06035477280d92022422c27680db20fe0ac402b80cf1eca01b405d908d0b5212640dc8d0b155e060c0c38541228e3faa0b8c5f72269041608286c082df35ec6bc87488297131466b802a82571c94867410d97b2022206bc34d138d022e0e885a280c7022c203848c80b31ba4947868b00b217cc242873b00c601a470780b111ba0a8a031c47312de021a02cc7390e661cc439a808d08d209cc02c899701ae085c14085ef05163e9ca228e19269a111c8c3926900c64a044978eb5120a22dc4aa849700761de40c040d78e761bb437486e10dd61a2c4a78aeb090a0a9c239933880b31ba4947873b011a1a2c02c82a5090a484a02cc73b0e721ccc37486e10e62023434585ef2356035c02c82a31c321b341d8918701b649a44aa893501724a4475a89030586239c318889d0c0a0d945cb40598bde1ccc046846904e601649019269229a021c4978eb51206250c4a8876d24920f5c1d391f711ce20ac32d859080b3023413992a5240649a40438eb5120624144708943242a06d406389552492196c249805911cd035e34587390bde46ac06b80af016e480c6dd808681af02dc39d868b1b8a0a8a046c68b0df20e5404680d723de06b4071810d103e45143e486e9113e3e3405b85f304e22f8206bc57b072a1be440380d6821b04342e3928f291630ac3ef802a821b0ffc22d40d781ae043412340d783d205bc0a58b1f02560a1c32680d68257052c0f4816f02562eea0b7c57b072a1a2c37c807b14062b348ba86ca8257052c0f1808d0af60e5434586f901fe06bc0b7817117da04ac8a5808703510a1e046857b072a17bc61590a30255052e046857b072a1be401383ff0b921f0463880a9230e0fa493481a903c607a439a86e1238a332c8a68b4f029605244a8892b0e560a1a506c1b710c9275e12c82a2934711cc8a5844f0946348420594192572465a4bac0c31a15253e37c85f90e6e1bd24a2c49b11c9241e2f7840a91df0be4607481b89de10c44d6881b109e14a2456c55b08bd15162a2808289b31364208407180e2367a416ce9f29191afe2a0859c8843363421090e50c0a4212352c54315ad119e82e90c104f63e021ddc2bd09324af43a886a486770894a1e8de2800700740148735229e0eec001833b15ee239c39986e90dc21cc439a801d004e00a422391871012018c4978433042620b436686c313462554318889d0c0a29fa19dc6bd0e661cc49938243288e4c1411f89030bfa22740438905016e0b3c038844708c64afc4aa80630936016c2d0884b12a1000e00e914f0e6a00a4001944714862272001c01d229e000c49588e70676255439887350052119c04389431f4e240c32d8c1688cf255447387330dd21b843988447230e018c318860517590cee3988735004e00a4a1b9445239a227448191c5065222b41b289d680070eec00e914f0e621cd40138029120e119c35988ef286e51148e692190c1e22740438903238a497c49a8809115a0b144978905086251bc4a788b70676000c4704467920e0eec00e914f0e661ba43708731004e00a435f933908ce461c40480630c6224bc21989448d7f00748a7890707761cd44828af712aa239c39986e90dc21cc400e80270052111c8c3880900c618c449786bf128b10c44168b81129d241e00e914f0e661cc40138029264e4c14a23823f12062414483889d010e02dc16792bf088e20248e2846312aa018c49788ad08d2016c24b946f03764cec45b43bb803a453c39a83bb069e2272474c023169613023c9cb6b0f262f12452c70f154d1e4e3aa8bc88b331c3c32845478b8a19243878a9323ae0b3c213914287fb446c9ed881c861f08d403442cb8e1e251211ccc390eb22ef2035c06b0a761522104c97511e101ae03585470ae23d74372853b0e560d7c1a584b703d207944748f530c6649444c484b9096a1bcc377914b04120ff43c9420987de34842418b5f0b3208e445282090596082c112838715e628341878ccf19ba2c8c43e8c1e861f2dcc3b193fd061e2e1a506c7590eaa2832579caf30eaa1d645a64af396da1d8c5a845478a761b942a3406b816a02cc056807b00f212d437786eb0dca1bec5798f530a6e192c39587931b5e1adc035835d1ee12bce00b80210a7626245cc4161978e30f462c8af312f22e4c0b09308986b063c22f4c33923230be3268b1e9857087c10b802a97e32c64030491d95b60e2248dc39729820e2248cc68307d6171c49b8c2b259e2fc42b484a1295a52c4975925f038250b23a5c8810e96477244bd0971e0a440c886910f112e431a383c3c914860cc448e892912361c1c48c4bf18d060fac9e68c2b126e4b3c2e394ad185e1be439884b725d62fc40774c2f8d060fac49b85c7259e52b461592eb185e47e2618c3a3140930be34183eb126e1be439885c7279a4b3ca5684b718564bac07787110cc103be37a917301de4f221f5c4611a860faa615c5c700f630ac6178b9d0cc130bea5891ae985724dc96785971f5d308e3ab8a4695c3471c2fc4a65855a4d420f8c1f115c251b235fc6bf0c0229922a3c6490e4d09b6044826c88ef11dc2a38c9a97a710a44ac4bc1a08216922e9c38f0e6619fc5e9939f0dba4562147c38d0b8e0a3c130928f0ba6) (q (ReplayFast.packedGroup 6 0x1dd42a0880d08a211a425240ff810a014c07f9087046604e484582fb211a13bc0ed42fb811608ce09c84ed01fe421c84582f51dca08cc24284731eca077c84442f580a6021403441e195861acc84841db847210e40f040ff83b603fc07082d99186014c5f983db081a1e94571891305f610a432486470f460b9c83f40ff918603fc0ed805317e60f6c20682d91fd600ac74f8139011a0d040f785d905ea422c04282e5016e0afc16188d722a241f484188a506ca148c4fc42f5a07e11a483f87bd05e90d0684580850756423c7068ee50886285450c851f142e307451142f5890a3d9216cc1db00a62fcc1ed840d0d1201dc0718e9f05b2185c70d914912e50b660ed805317e60f6c20686891bda37bc2bd8b08854b02146d242a3826a3b92143c133202109c6a3e852683b7076c119c085094907860348ee483b702146f68def08d204e4845811703b6421c0f0848500a6136c241840322a239647b2917b095611544c480391a3201a40d7d03f1dca06bc366907f03c709ec44241af9dca06bc84741e19bda37bc3ca86e50de612d46ed41db8272045c84581e1210a1e548d284b503b5078609990110272422c264848508e63d9484483d9026a3b9421c81df0b1e13b4045908c83bf10e4a3889ea83b7109c8438431047213bc2ce908c835f110c36941ad828e40420c0d4a517ad03966fa897302f102ee5268fea814b061c2a083411fd5021606780d51eca3b943d381812122035477280d92022033c7b280db20fe02ec05880ad1bda37bc3ba8777259220343c180a501ca06a484581af1f6e06b4846808503b64214220908f0d86183c9d4918b0d6a0f4c844865908d6124422941db89be45441ed8e5906aa014c30f86190fb213dc11940859dca015c017806d210e3f840fa843b09be014c5698c19211e420c83e8085207e44740ef84690306061c8c8926d1fd5021648385ef08d24ecc1398084835b3b940d4908b005e16c40d690871fc210ec029908f0d86128c234911d010a40fc13982770bde4ecc83e41ad8352422c9ed84f9210a306c220908e835310fc2218439210a423c1aa908681cb06e40d4908d211610fc21c80e7210902963bb87830eea48cc95a81812122035477280cf1eca00bc06c901101b641fc05d8ded1bde09c407280a5014e06e40db81b5211a420c7f5861d1c36359c074934506c641f40f19089244211ac81f9085035a039e701908681cb1dec3db87770f061dd411680d51dca036480880cf1eca036c83f80bb016203947db818b253a38fc0ed887f207e09cc1e3907d24aa07e4841836308e220647f540e581b641fc0678f6501aa3b940c090910eee1e0c07282870ef61edc06c901101ce11a436184a30b4e0f440f040e781b641fc0678f6501aa3b940c090910eee1e0c072828701ce09c4964805701b2404405d8a91054641f417a887f03ea060c0c393691fd50a8e2348181212219b42318d4327be4694842860b0d16401a143c58b223a09cc13b903f10c241f2073c2710302424406c83e312c24ea460e82a309421d6a072d089054a421c0c090911bda37bc143802701ca039c32142a584e2422c3ba92330302424406a8ee500ae033c7b2806d01b2404406d907f015e123c9b0942715a613b427785fd2106423468084a10b450a1e84482710ef61edc3bb878301aa3b9406c9011019e3d9406d907f015e0a1c2d384a110464ed40f08bc51fd6060c16b817b1c62382472c9084850f422c0c0909101b20a1c151d08b2022286428385a921190a1e2168c1b0472187c3968a190a32288a138c0bb019e3d9406c9011035206bc09c8fb6835f1dec3db818b1a5506a60dc81b7211a420c27d8ea08303035477280cf1eca00bc05d818103523f8403081a9210e125c138908d01b641fc15880d51dca015c0678f6500da036480880bb0eea06bc43281b51fd506a60d4908b04e242342d884f9102d09c606d907f0562035477280cf1eca00bc03680d9202202ec24c81b915bd091e09c908a8353060484280db20fe0ac406a8ee500ae033c7b2802f00da036480880bb087e2bb43ba81a9211a12640dc8864835302ec06d80d5019e3d9406c901103024214772802f087e2bb40d4877b0f6e1ddc3c192c900ae41fc0588ded1bde06bc7f58187036a24cc43f80830102076c1d792cd211241f42348273078e3edc24b855724aa39c48418051210e0dec337866727660f8c8bc85f2835f1ddc3c187750302421406d907f01aa3b9402b80cf1eca00bc03680d9202202ec0d78ad3210603a40f1846b2112156c9a288ff030621fc1be907c83c702140418277030649b483e41af815e02c405684970926421c84492b70ab62d7c8aa41a98efa494c3bb8783259241fc1588ee500ae40fc94e911d03be09ec7db846b0306061c16c90891fd6075c07192cd26d21264846418181b641fc15880d51dca015c0678f65005e01b406c9011017637b46f78181210e125c0d4908b08722bb43ba87770efa48cc56988650f06494c84181b9036a42347f581ad207e077c13d81d705b106b606a80d902b203a405681ad09da1424280841b07a622420d6c0e901aa036405780ad278203ac1a28dc7174607f48b986230ab2131a0d4c181210e125c06d907f056203540678f65017606a40d6806d1dca00bc56f41ad81b240440dc908d0b62205a0d4c0d92022) (ReplayFast.packedGroup 6 0xd47db818501be422c0788d091dca066607a9084832749dc7b24041810a497c01a8fb70f422064020907f274e0b0c3534041806a3edc06f81b50f42059c2a0808524be03fc848806d21060b24020908707c6461c91585cd085101060da806f00b6125c02040ff858a0b4483f806d210503d61ee804926f903c601a8fb701864d2c1d7908d210a380c8a590870a8210e452640c18a82452a036c0c71221011e24a85a700f600d47db808500fa00dc07890110b7207041cf908b055213bc0368099037e420c164804724d603a483e907f04ee0304040818302f20d8c09d8ee508722fc43ba92b5246635bc98c40c1a0fa422c01a87850f024a1495a89ad210a0f748a58d4308e6455c32c9315240e222c81f406da11601b403d8035010a03d405e80c11dca41fc99893a724d64244841875115a242141ee914b1a8611cc8ab9315082503d6277849500b64a2455792850a8226b48a5908481e301b424a805b006a3edc04281b9017e062c68582a90392497a070c0351f6e00dc036849500b6169c06f81bd0312029484585b9202202fc4118d7f1a161ecc13982a92472059c40c854106c6092c22f863b20f9029601a8fb701be12542778ad70a82452c842804b935a3024684403b89de050c8454035814a421c025813901fe37b46f78035007615c429584e30dca1bcc6ed403b81c2012c8428139211604d4772843f01e100d605290870096421409c908b01fe169c3bd884f006a109c27681351dca10fc4898528806b1ddc4088775014a421c02590850272422c01d808507a60f8c844813502663b948088057087e030c07a908f006a0cd425392591eca1b0c83f846b126642441588bb903ae398201ac04b210a03fc09c81351dca00d4845843f1bda11a424d83fb0bb2458207ac0ff0272012c00e802301c218cc39780f5093620b40ed40f5827203fc319872f00964214052908707ca473c1f38085094e4ca4489894481e300ec07f80851bde27ac7b2865f01e20cd2053c03515d9029607f80a5009604e48d284c9210a422c218803b0b4e0214099914720223fac09a8ee5006a030c03087770ef620443db8923104611a411940a5807603fc0428def014a029c7b2865f01c203c607a8a5a814f029407f804b00fa126c2b98139211642142188135014e3b94844848d017a123c33f8e290bfa0782052c1392116012c84284310076021419a8f6501e2422423581351dca24cc4f581df0eea13bc4068133211a284c80881d1014903c6042803b066a3d94053c1392116012c8428431007604d477289eb0eea48cc4d6908d268a029a025c0ff009615a40c9908701e2452c844419381fe012c2b984e107b64792078c2a300760214025848b1eca04e484580ff03be13bc2d7908c809704e4845803b01fe169c042804b210e016c8d68f6500da03c4844848f032604d477289eb017a077c3ba877b09da13bc3db908d0b6607448088b7910463fac03b91b70172046c1548a0d2105064e02590870272422c21c810a81e3012c84381392116471c7728439238e3b941ee8473007646b47b2804b210e27ac3bd87b7109e03c426491e481e304e4845803b01fe169c29284ef01c204cc84693691fd6208c808404b81c204e401d80ff1cb23d4416c84db0096126ca2d81da8097038401d82d909b6454472c871500a602146f78cad094e2acc46182828077012c842803b1eca067c80881991fd606d40d280ff0aea060c2d380851bda37bc09a8ee5006a030c0ee87b525924d5c030908f087e34a484584a709124e22025c03b1eca067c80881991fd606d40d2804b030603fc0d680f10217471c77240f1a10e169c6f68def018607743da87b7259203c481f943911c610e483f908b052e4e22078cab7090a37b46f7829305160a6c83f907d03ea28a201dc1931fd6066c085901101e23b9401d908501fe15d40428ded1bde099484584df2712120c2058ab3094d099603b80bd0306169c04281ad210e10e44f587770ef61e0c3db81dd269606dc846908310ee362c123d07d10fe41fa0d6ce591ea22c7a0c9c10b202203c4772802f017a00ec842805301fe060c2d3808510461ed43d992c90f0627ac04184690272422c2218439211e421c25391510c8e32b2085c1e901fd03c601d82f5210903ae84882b120fd00ee01d80bd017e06b4772403b848e00ec15180a79fd603fc2d3843f13d61dec3db8823050d00ee07083ef030603fc2d380851bda37bc0e48193033640440759087086200ec234846b2112497c09a8ee5083a27ac84687750ef645642ad92330f6e1fd423181dd04ca19940538367084213b46c4403b80760bec15140eb8326404403b80e10076060c07f85a7010a37b46f7834108d2020c3c387b703ba06e40db908d2106141c55a80eb068a046c08587051bf203c457d43418326404403b803b030603fc2d380850682020c3c08787101a1edc0ee80a7037206dc8469083256e21dc6c890891fb63a0a1a0c46b21120dac8c480ff010a37b40cd88fb094d0bee4f580bd1b650a9615480b880cb01947724233866a3d9207fc13901fd076e32b863d211d03fe07f908521160a94772843f0eba076c7f3808a83b742347f3871d211603fc8428133202216a40ed881b131210b484341db81fe421404285a91036421c4b0908907ae12444f78ee5006a10fc061806109aa))))) (q (q (q (ReplayFast.packedGroup 6 0x421c21c806f0306068c0d080a50d9612a2037c4ef006a3edc8d68913210a133c13889ac808302f47b28479006a3edc04e8feb01be02f47b2908b010a03fc8428041012a024c0648183003a3b9468483af08be1e5c04c85411a71010601a8fb701fe421401f809d1fd6037c03780bd1eca422c042827300820074021804d08be1184772903f0a82196402b843f149a404410782a904b641f40f982510f9e4b243b5806107aa067c843404181fe421401a8fb7013a3fac06f80bd1eca422c0428091030634243cb822d008240440d1816d08c615040b380990f3203c2020c0351f6e422c04e8feb01be34243cd81d1008105b61ca8ded190103fe05e8f65010a37b493f854d11a2395c07ac395190103c609d8ee481df037c0c293651031027605e8f65088e02146f68def08f203bc846809d030638740488e271dca059400e80c50186118483f90110d020a548ad8976813b03c42ae8def1bda021405e8f6501de423423c908b013a05b40e08e1d235a4044772841d210902760788555006a455c6f78085017a3d9423c908b1f6e497c04e80911c4e46b400c801d210a244c0bc8461099e26041c686811a2d02760788def1bda021405e8f6501de423423c908b00f6111c0ca8b05202206e404e846101ea3b94061816481eb19641548043019200ac139825b03de162483e825116aa03fa04ec5a9006a3edc1e983dd07c6421484384cf086213bc04e40f19bde37b404280bd1eca03bc8468479211600d47db931725a2462422f8195210a421c1e99011099e10c42c740ef88f2156c0e688ad04264c5c00e819d01261a048ac85a0817b00d403e80bd202203d484680ef1fd6156c9a288ff071e38b49c540ef817a404407a908d006a3edc0c5908b01be06d40e880410f36342407890850f66452c91c88ca80831ed402040bda11601ec01a8fb702763b9405e80ef210e10e44f581e11fd606241d7819b018242120f0c13b1dca422c0779087087227ac3bd884f088e078484680351f6e156c8a587c3210a13b4267946681df111c09d81e1211a3b9484580ef1fd6156c2d9917c81df02f401a8fb703120ebc077908483b7021470640f5888e078401a8fb7006e422c0428ded1bde02fc0dc818b0b5236040ee846901ea1ed48429285135a076c84341e19dca02f40b241db87c645ec8c5896106d6462425384a50fd617349978a2b132641942ca85690dea0dfc5138a82833f063480880851bda37bc23c918907c62584a3784a5265e264c5d580391c4d063606180bf1dca05a69228f6482cb059484440bb806a3edc0e181c9017640420b2d08b1dca02140b284a5006a3edc018808508d211e42398f65210a10fc17d81830316062480889771fd5059684580351f6e3b940b284732886126c842843f099e1eb45e241658b4e422c01a8fb71dca00c448487750ef648cc4278169210a10fc267816482d300d41ee914b1a86455c0b48083265e52b42e3840a82d302142274165935a149484384ed12c1020e7728083207e021435e86cd09361b0c83f9091018a0ac4471877d24a64a5416d8f6504e649fa041c0570b4e00d47db80851bda37bc02a85ef01061b3424d86c30d9241fc06e840b031a103c6908cad21221d24158913307ba421c7d284e5092e3d947b3878f0b62404484681b9031625d2041c5ef00aa00d4041840b031a348489987f703b5020e042844f0bde00d47db8ded08d212042428f650106060c0c5818920223fac4ce81c11bfe3ed43ee8224810702f401a8fb70062020c3c387b7033e214c0ed415fa07e09ec83f807d164e021415f922e81f711cc69040118022042a06ec481094a15c42054011806a3edc01b808505f627ac44484690eea1ddc1398803246608b490581e120fe00447f580df26b203e4264830b13da05a46d185f1006a3edc06f808503ea495c44982bf06c619c492f81b302c9004683f827300aa230c01a8fb701ba057c84881f5195a421c16f83d3002203ec44541f5a12218cc2f493151a8642240fa908707b6178c8a841f587b20b7a0afc0851b45037683f827300aa082c01a8fb704924ecc92b889303f211c415f85f10bd20d8c841815f211a037407c827d0faa1f9c18a92bd03ea424206ec0dd101219c40fac1c9266107861398055006a3edc01b827720fa4cb49d981f906163ed42f885e901f209a413780dd101219c20ebc3dd26f646220ddc13b2021067e2dc819f202106b6772903f18ba41fa0d2c0ef08e6011c3c7901081df06941ee917b2316258401a80851bda37bc239836b0fd61734077844f094a233446d840a834b11cc4b08085109a46220cdc0351f6e062406f87750eee08b43c18167006a3edc0c480850376420c8cc926b048d03868a38c2511fd011e84380851bda37bc070819b1dca4c8425384a5211a011c7b2804301264d0470e419b81c2421c01a8fb7010a0174061819b0eea1dec91987b7034a060c0c58f6501224c5c8d68e27003a156c8428fe108c207d41ea841b09da072470d91f924be09841c68366834b0214252819f8b4e16c40ee81b92119066e01a836d1f6d038684381d5006a3edc7f580df030a06d40708ee50062030c0cd87b50f664b2491c806102ce03047f0419b83aa421c0708ee5018600d47db8feb036a061469540e19fd600d40429321094a42342da80e11eca010c462809081e3) (q (ReplayFast.packedGroup 6 0x1cc01a8fb7010a37b46f7908b099e004c77280151fd601dc01d8541039203a48a388ff0ff20e3c02d843d211e02e40308fb113de0b540704061a116010c8428041211200d47db8009002a3fac0398491037200340098ee5007615048a388ff071e07549228e2c80b7002484585a90afe0754614944f0b7500ee84580351f6e010484480090086421400a8feb00e612440dc800d00263b941eb80851bda37bc02d841f10ba4eb401d405b839215fc0208ded1bde13b427791f9210e109c21683e5243e11fc52481ea80771144234846b094a129c04a8f64802b037c0c285431a124d8c4cc400d810a0054276800d1dca00ec7d49086807700ec004400d80ba00542768043210a01040428ded1bde01842208fe1211e10b402d860f094e184c848800d1bb60af415b9083067a41f2030c043002a13b41549085001202140309087084e008c03780b880c3026c15480412112124420b8e290bfa018483f80990d8e1ae204cd09116761a6c847805b178901be020908903924ee405d4015813600d47db8043210a00fc0209089002a3b940378099210e3f841ad40998552021427e8427085a08e401184411b76423c841860f057a4242037c1d5006a056200ac06120fe0aa401a8fb7002a037c7f58077039239d200ac06120fe255c81f80a30136010c84280090372010484480351f6e0214037907d056a0adc0f99083212200546c381c50f6e01dc03a85a71e7e0772037c06120fe0aa403c806f21220af484181cf1ce901be02090890012124401a8fb7266207140e485a71fd606143524061810a0abc15582b1210641f484880791b0d016e36686c301d5010e0209089001212440dc8073006a3edc8e38ee50062030c0218feb03922b7c03b80850549012e221843b211636fc84340439dca00d47db8041211200242a1858c801f13b472c4009a11a010c02090890012123c84384932122003c84580351f6e380c84284cf0a0e35042138c1b14964b54008c9131859003e8458e03210a10f4008400980124244021908b001e06a4772804b238e4212025c0092122010c845800f211a10c421e90870023423c2838c1a801f0024848800f210606dc021908b211a01048448073006a3edc042804b1dca00c40618aed00c21ddc3bd82af056a1e0c3db907f085e00440e68f651fd60a140c283af156e4212025c0092122003c841908d010a01bc02d804b056a01c60e8842e80b7010c846805b210e141c84580351f6e380c213908525aa133c47e406fa11a02fc0638f6520fe01d40e8933080970024848800f210606dc020908900e6021499588650f061ec4008921d1ec900460db80351f6e062c71f806d04e627cc83f4009801e420c0db8041211201cc01a8fb7057a0024842804b1eca00dc05f80110216018602b80608023002484280432116423403780111dc901be0258f65006a3edc05f8009210a003c84182bd036e4234020908900e6380c843805b26561e0c934815f1c7d01868f38aec80970024842908d010a37b46f78ab7235a12141ca816322b21292004c00f21060af40db8043211601048448073006a3edc26780131dca012c004816908d6352a025c041211201cc021908b001e420c0db82bd00263b9401a8fb7248a3d9405f846b18f24caa009c057087e030c8f380a6801f010c0ea803502b200d47db80432116003c84284cf211a010484480850026424493e8d911eca01dc2358d4b01be3faa009c0351f6e003c842803f211a074c042923520fa07540209089056e004c6c5807700ea3fac0d389011eca2284235862e80270104844907d0cb6421401a8fb7010a37b46f7907f24d240fc0f9920717661f4c7b28771002611a42528095094d003e085908d0086422c00780118872039a007c0c3006a3edc018908d03a6021491a907d15da1ddc3c1800f1eca062c040887f04e62c9c83f801105864824847400f8eee482c3ba92b52592030c01a8fb70062015c0e98085246a41f41cc8041211201d455b91ad1b224e046c58273030642447ed82a920fe37640388253240e003c0da8d128087012c846804300c2050c7f04061a11a16c404284a5095611a402580412112010c84383d9091e00d47db8481090a3d940c592770f0220342298143008237b46f78ee50876423c36686c31a5206b47ed80550bde0a249d9404ba11a00d47db8085009601bc7728031018601843bb87830b6212942348485032501be0ed804b831a01048448043210e123c1ec84fb210a16c40258777006a3edc01f80610131012e9d680412112021425284690d7e1142021c035010a010a023c96b0b39010e27c85b1094a12ac21391f30b3a15b444a846d0a7d010604e806f1eca012c80880351f6e062c0219085007e0104023846902863b947f082fa813b010427e89608133050c772406f88f201ba04ace1d26820322037c04b20220104042804712c214cc252404b827e0102021c1a5008300d405e8f6500de010c0258041210a11f40eb4041812a060c02583e3013a3fac020908d037a00d47db80df017a3d948458d090f2e08b40b3854108f2117a04ac0bd1eca01bc021808526fd012e05e8f6500de010c042937f00824234845908700de00d47db809d1fd6037c0c1804b033101be020908d013a3fac05e8f652116111c0428ded1bde3b940b280c5018641fc8088479033e) (ReplayFast.packedGroup 6 0x26e03880a50e66020c2b68685013a074404b408380e2028c2b68083093e02dc0ba809b2702158a051c6850ada028a041c071014a1a1404980990ada126c24f9395016a02e40f687410d5e0264399809d116a0ddc1b98083047a1c5c16986cd025218aa041c6af0106192c53c870f0e5218846ed4083922625a41b0943d201a41446138b69010502e603887330ada1a1404e809314ee1d241b3896906c2244ca1e8dce816b126c399856d0d0a22d405a86df06ee1d2205ac56d0d0a024c03880a509361ccc9ca80b5116a026405c86c30d9a194c37b8a7706e60b4c05d82432736006c25b8caf1aee123205dc49b0ada22d43998a7706e61b0c342809300e2029404c849f03da02741b186bd0672193c2d180bb01861c0419390272056408c80e90150cb60eea05dc701064e41748288c270776416205cc685012601c405280990936127c0f6856d0e6602749ca80b50172046c05d83490252168c4c7835d1e26220431a90792076030e48b835303b223c205dc237048102e6342856d0126126c399809d016a22d405d863501721ca205dc733013a02ec05ec34b0e5225a205dc20920b602e631091f8816b1ccc04e86e50abe168c05387110e3218844b48635122650f482d40a58d0a15b422e8b310cd219d40ba86ac8147005c1ce8b8e813705d44b38a8e813305cc82280958e821b7c8bf407180e211742b686850136025404c85970b36022a04cc7330ada1a1405283750e8201c422e809b012a517c04c84590146098c24d85a3014e1bd42eb864b0cc1029e38a87110ca50296399856d0d0a01c422e809301361d2436f898704c6025482080a380f24e5204ec6fd2625025639980950ac1026e39983790ab61d2437e80968133126c049807108ba15b434284590132517c0478263040a01e4399849f272a41043a0927b01361c3c330409b811e098c12782e50d9d02663998b25012b025c36e9312811f09ac55e89d080e31a142b68733012a1d241ba837106f2158c72e84b70986023c246849b093e104400d8070811f15b40498685012a20bc399874906f2158c1b88375093e023c00d849b00e301c472e86ef0ada158c39982dd0c3602dc3ce40958dba15b42af8a8f0936127c9b393a7085e168c34286cf0db61bdc32985071821024e2b6838d0e6629dc92e4085868616b2041cc21199207644d240739f5e168a037ca5d08064a5c08340658aba262a030c30d1679016e4c2841912f101363ab89de801f003c535404b87160eb44774043939e28241a689e280670d2c019872b1fce1c3c1218245004a02dc098403383fe0d2c58d80431c2e290c01991d703ee4f3c97f9269016a0b3c2fe90c71e0a4444062804b0722086ca3293ef122629b40138a7516ce1a849e483e321fa38a4881404b869607fc58d80431c2e290c01992ff218e475c05880b503ee42b473291dd04ee3e1c026808f01261e3453e88010bda226a019c34b03fe2c6c0218e1714862c84654804b06a2016c7828033260a0b0400d8021004a00a4100811907224dac97691a301ca4aaa019c033215a07cc8638e6b0422238a02dc34b163632a40ff80431c2e290c02d8e6b00c208fc05891dd07220a74402833506490186459834b003600a4100811906420e440a38c911355016e98282c101a6006c010802905ca0e4408c404ba0c2244c5a24043877247644b94041a5763bfa01dd11b281e207402a8d24806b1404a0f4015a7622c1a008cca121b5003e34c869514c5003605882c528f500260218ee50076003c842800d001210fc27e908a8013003401d84fd001a003c842803b006a3edc042908b227a133c285800908d212947a180108013003401a800f1f6e421484584cf0086048c093804121120054846849107ae3b94018800920220fe44078813101a1dfc22883a713d615047f593931ec900560068507007500360049011001a005484681c71a3d003601d842707ca10b4007908500863b940049011006a0214220843f211e422c2dc878f09564e5c0064015806a3edc0218ee50062019402090890922005401d8427004e003c84283d7001240443ba880d08a20e9c2a08feb038205ec0f484d4802b00ec213801d001e42140209089010a37b46f7846908d600547b2400f8076003c0258043010a016c2528083094d016e6f78ded010a00ec0308f6522a23964020908900960d5484884930012404401a8fb708d212042418e031b7e140c846908b00b6157c1d5806f0956169c8ad80731fd6065c8a3407381be0624352406f8086192c0d74061890a013c00a404b8076454472c908f11860f6c01a8fb700863b940188009202201048448073010a070c7018dbf00960f248468c1d055212440309083037e01bc998907f018a2b7a037d083211a42443a8891318b101864618009202201040428d872332178c7ed85cd143d016e99a88db1721010e00481ba80770024808813b001240448438ee5007610e409f908a807700d47db803100760104844908728d24d8201dc0092022070c84384ed0076422c277908d0b46421c01d908b09de423400485b3202100ee004813f2021005600a84a501223e9463240158912058c8c1401388d62322006c64b0a7d0026009800d006a3edc0219085007e01048448009092206e40398ee501862b7a009c143001a01048448043210a002424881b903aa))) (q (ReplayFast.packedGroup 6 0x2b3a052c191124d021658f80150ad2126c02d86830e4e3d4c2d8808481371a0c00a805b0936299c58f864d2436025417487f28133442c8638f052206425c2478ad4812b12dc89b40918936016c2304015985e0052041ca8b0d9d005600a80718a7a2c7a00ac6830122028c37187270d0602440518071003a171421491a7012a16ec2b885750936016c041891310660fbc8d691e5228e00543e5809881071a0c04880a300e200742e284290de202542dd87470136006400d857500b60294105821f00a201545c5815912b20d2c04140a39f8e17d204dc01d002e006c1108111114e17d2048cb1f0d06026c2f9849b00e202542dd8571081a0f6c8c88bd1231e12842ba809100b60fac052921b13121cbc393925106be090405186e704461fcc8a38e9d016e2f6c974861b017a02ec01e808f165a443c5b390970c02266a05ec34f12f502ee58a8fa08137025405280710b7615c424d8683231e1b8c2e487270b8a10a404d40a580e2126c04a86830df230bc05285f510661ba437886e300920a84053c57128590296250926680e301c40e885a4813717a44ac86d2813325f44cf898502ba263204acb1f0c9a16e409e872e81271cd404e408587d60f0202dc49b00b609d458f4015802a3b42041c94b02c1016e04186c3010a1a0c367948b094209340d985c70be60fbc9e6820b29623884038842d01261d1c2ba85690ae216d42db85af09164b3c20680990696475493391470f9a026c0518991014a029c1c182ef05fe016c198889708ae023e04784430872441a02dc05b0a2a025475f8ed108722ca204ac4570fae0e8c04a8948814f171ca5893cd0d061b3ca45824d0416049438340a5923e4f141d440a386362cd204dc7270dce1c4c1af8b35094252c44c883830e0d0266341808509421b3ca45824d024a021434185c70be6024c2ba85b50e5e15c420685b7279a388403887310df21c6c18c8a1c812b146c4a340938d06171c9e687310df2095448c867722d6081c144809d0445023e21b8f08810b1b3448c86c713ed020e61989f680e32c7c326921a80b723d49bc885719c501064f38a0f074629d2015cb3b084500565ba8a450832288a002c09306c61a142b68733013a005402d82251cbe1be4559812f093601045d7809708922a242af802b0ece05d41bc837706e61b9425e83ef00aa17bc5108005109233fc0f7849f238e46b49ca81ed0f8a0aa404186c700e1013602689e880e347e44d08f13110201c43a587890372244c44b8791106a0f1c1e58f731dde420458e90ce81071af4098832716fe26840a2888100e202144898083168e2d82042d12d12a60eec887408392262dd42ff8603214101c678c912b213a448458c8df08083005404987330ada1a1404e805b044a2acc020802b0bde0154111932d0936089437c8071097a1564050891a80e31ccc8b98509008d010624d856d0e6600540498685013a016c1128ab3025e472403d886328be319c11294c10082246c05080711d4e02ea038c6f90e41016e2b68733021a05cc1c785d30e921b7c443404183f2023a015cbf709190056038812f00e202542b6868500e21be40158913119a1ccc04e8a8900b625a41b08b750082017404186ef0dc61724042939b0852002400a85e514da288c5078fe50eca1a7c5604083919a1a14489805b16ea3aec2fc83ef0ada279c5368a2313a628e42e182f10aa211cc9538a44808301c42b686850e660274544805b106e2ba46cc804080b71a1432686c10bf61bbc6a18e5c808315b43998685013a2a24038802b122620dc466896906c22dd40208083085a016c038856d0d0a1ccc04e802b06c225a404c8ae080b73b647698ec31dee061c02d4099919a1f0421486f912262dd404987330dde1b8c042939b0012005424d86cd0117220429f8fcf13790106015856d0d0a01c4399809d12d20d8404188cd0f8210a44898b75106e41948e1859b180e17e45898085048601048a780451202249a041c071119a15b44898b75106e024c96e8ed3010611e4953408599d62a12041c09300e220dc96e8ed9119a10b477b805b030a3b3424f865e8057020c2b6868500e21ccc04e849b005617e43778129024a168c577402b85fe15b439980711566350c1ff8407010a3c3c72e837902ee2b2401540858ada1ccc0388ab31a860ffc2038085093612f40454085975e22c42b1855f00560de497840838ada1a140388733119a0274049928b0106021404ac17700ee079c326925c810b15b42b1892103a60ecc3fe4083a5161be40c7809710c6517c49083b3010901c6399856d0d0a02740498071014a0264051808308b2025c431809b017a029c04b945f0d0a02546cc8479018d025604a80cb0dce1c3c414838881974b145a0939b059e192c36740c9938226a410689e08137024c04d87330ada1a1404e80b8817b15b43428733013a024c05cc8f10eb202d60658a6081371a142b6873300e20294041809d012e116443180a30136029e490849f0235026e05a809b0d0a15b43998071014a020c04e809708b2218c04a874928be024c04c80a309364e546cc80bd0d861b34169836f0b46029c37a80c70c96209c2eb919b0036047405c40c7922625a41b0892711d6403205ec0c707121b9c37880bd0b46188482d8729146a18d2063cceb0177362c36740b9859a1a5a05ac4790105) (q (ReplayFast.packedGroup 6 0x8c60180550f564ab45fb803718163ed4070830b1c36049403692770f0a1e6c07c80df01033fe47fb84351da501b605f830b08d2022c7d8879b18c649541de87850f6a2aac040806d16c903863d580310e02008c0e18b0100aa0c2c2d385b90b621c7c04392ad18063ed470d81b517ee302c01b89011192022c05f8aba811703f407c83f101be3fda043c0310e02008c0e18139160101560e180310e02008c58081391f0900c601182f70dfa1c041ac8111006208d4a548393127604d409c873b1aee0bb438b8653034900c6088835900460bdc37e870100aa49a4495803101e6045409c8d770e261c5c329863502c100c63808359022249a449580550f561bf49568fb5255e220c47693b31c3607f426485db010e04fc0b383011ab6194c31a8efd1f8a40a41188fff006203ba043c5db00420d6417b831f1f6a04440e392ad0e0224ac09281290f56008c37e8159166e24fc06c847316fe361c0f68daf244625fc043849b01160382088d1c7022105868758efd08720612088c2f70e020d6449586fd02222e8c090c713163d04463808359125604443a7812102521eac0e794a91276244c09c91e505da0e848d681e72422022a088c35902420bdc37e87170b8a2f2c5d181c907162a8c0e794a9122605841d08110839f230c8a441c98726230c3dc41c785ee0ce419087a900aa1e320e2cdb10d661ae4227865c834b4f9c31a8b0a813b2b8c04e84a481170d6438086530caa2d4c48980151276022a043c913038e2dd2011c6fd038a0f9c00e82f7004600a41f181a5010e1ebc01383e5039106960e283e707ca0074013802300520bdc37e870106b206943d781c995fa10b20e3c6390c6a00544a041c58252109a0e1c0d50385069e5198bfd09c9061e0a1872a80970ee4621804a827725cc0c38e16817b14ec05e81150dca1b9c272874723d104ae3268bf4818f04ac868407fa2761a0c852944505c21b3a016c0c71ddd00665ee8d62802702fc0c581b927d20db2005c0d500d2383402290e31f8a006487b800b21d607141ea84cf0862163c09d90288017006487b8069008a00b470692450286002c0c181a6801704ec8718fc521ea133c7bf9029001606e42d488c91afe004c234891304e643c48c4872f11e601fa0d3c01900d2499c016801d248a10a42138007038a416c7bf85fd001207c485f90f7027640a40dc85a9024e35fc9d39056803301a400e81c9248a38340348019008a073c0e390e31caa074c87a8155264216c40d3857b115619ac0e687450fea156c24641d3886202ea0e7cfc50276002a0e3c069003a071c0e4cd2f21d5071e70690e3038a143c218872f122625e20e2c14321e900ae0e2802a835b0a349d9417b82fa05ec00c81ac8387499c18741c1a33e2ed20dfc8b90eb223020dec53d06be1a743a3815c8377005475b41b5836a06e47fe41b78c0a07c202fc08f0132017a0d9c229053d06be2128652835b2b145df838483534cdc15340e18d6603820d2d1d31255068e06282ad230a29920d0d0bb21ae0f1c810419f9ac635943a4404989d601244a6419d984628fa0cdc40b0822013c42d4199885633fc96a41978eaa02d20cac7611975064e178870b173d064624184a2831f291c0c6c7591401045e3ac8be882271baca2691ce8007000c73c4061880a23dc08b87bb08061a2408991a500c1061e92b94631125061687a81371fa905de8f185991e8505d64008bcc82e31d8c4a0416d8aea05aa036c1b700d9018e2bd806282d318540b8416787be13620b2c70118d900de018803682c74a5c2e5403583a200d20b0c6f30475057e0ab8bb082bb3d440adc53d24a216ec5bc914f00320744098411b8e6a171437c868b2276028c5d084c105fe23a207fc7310e66000c23240bb93fa289201dc6490d0603fc49880bb080200ea08ccfd112bd04363c98015225d042e085868b01e2043449888cd1546207431083db0a8d043608c810b1d6e046c1b08a8d021a28140ad84f102ba1c243858b5a82bb4fdc50c8a8d18d6277c0ae86d10a961fc4196415d947e12bc2a8876f07de1f8c26992f882b73adc63593f7021a042c08d83610a761894393820b0dfe4bbc3f187ef065a1d645b1410d82161a2c086893725f24ca410f85c907320e6c097838d15890436085811b06c22a3408d868b021a05148b7410d87360e341cc913b0d160434091c12f23f20e1208dd13b04861a2c3318a550e521b9c37187110d8217cc091883f0106046c1cd81478f8e04be14088a881070ee41c683571ed2020a091d13b021a0ee41cd8cff0237004408ccb7d198104362e3948b013e4f24147830682171934083c91314a903fe32588cd1002151a078c70113be11bc4e540eb871a0b844eb40e792165212072c2d71421017e7ea90d31e363e4c887903b0316017a070d0f900562eb2065c35f1951031e77487251de102f61af8f948177151c8a040a587720cca04ec015094d026e748803f886a39fa01bc037007e3b12048d4171271021639a838f1a2d01be326806e80b715cc3ee4015985e0054341849b012a0214704805b23f2525a042c68327fe024202dc0150ad21a0c24d809501361be402d808501560fac0908a70810b1a0c24d8015012a026c48985690e66016c1f5855f292e16c40ad80850dc61c4c2fa80a30be60fbc05280f322ae10348c891c9013a) (ReplayFast.packedGroup 6 0x2e6a02cce53140900c65bb81a107860f1480c40038c9a1a0c00a88d3151a00ec0018031150e249405e835f01e61b8c37f872f0be6143c1f78971021a038426b8839108a063c20c84af09e500c600180110c9a1a0c36788d3151a00eca53801503f600c402c80891d4e2f6c969809706ae0e243a3805f0a1e14ec25287fb000a123411383ef1cbe1b042de89710376013407082f100e5017e8b787271cbe1b947a340598c9a004434186cf11a62a3401d80311aa624dc8a5845d123100c6127866d158d000e00180110c9a1a0c36788d3151a00eca538015124a02f41af86e70dc604ac8e885f304322fdc52183cf07722f6c9698d4303da129404e8481020237fc19880ee800719344698a8d0076004432688d30d062a34216805f006211cc563800280630ee42fd926914862ae405d40038022193434186cf17b6234c1dc805f0062000c559839700de2a3403180591cbe04c202cc0150d06193400880590d9e529c4698a8d22de1b042fd860d0a1e16f41f7814b12e206ec02680e105e601ce3858a3d1e75017e008864d0d061b3c00a89191f622b1c35d4059803a47248cf8801231d00c6326868300b200c42408163291a127c24385fb126e1b8c32687270a1e005434186cf00222f6c0f68e5f02f2082c3b38a8d085a394c51f8a5301da0c4a018c0110c9a005448c803080b31d1c008864d0d0600549f1857b186a00c65638118802330bc0888c2f22761a2c2fa94130146004402c874700720e541488073006201dc02f84c50abe11cc48c405f8d9e17d48a5817d22d6268405b803b0d7500c60398c2f0d1617d402c82910d9e504c01c83950e8e004410e83ef014600c489d807f229645ac4d08169010252440d3805e81031b3c2fa820b002a00ec0408a5d1fa10206059812480ff2ebc5ae407380b230bc5ce807280bf0ee48e38e592296042418b8239011e026202cc9a10d1630bca0985f5043a0044046805f00b21ccc37c8ae70e66028c00a8095200246442068081097e159a02cc05f011a30bca0980150afa1a2c4d080111a2e0ee402c80fe80bf30bc345805f17aa02b202fc68b185e504c26e8989011a29742fa8011238e138406f819922760904393871300be46b403f83b928a200544f88faf02f616ac00883b900620cc4a59405f985e0ee448c868b28a200545d49257051627c4521805f01750046617868b0bea087437c80ab013e00442bb856b03810236617941301d2234c546808c82130ee452180990a222f3a04cc099221d02366178015011a504c8c881059f5e04c2074ca99153d00c661780150d16042404f80310bea087407440318212027c617868b0b8e01fc085890d072208740828031235a3e62085cc2f0dc61ca400a8109013e0d74085409f985e1be4055809f0dc6171c394835f0021027e617868b0bea504c10e8011022e11ec04f4109985e1a2c084919f02361cd41c6801128a20b1c2e38bb4823730bc084801501d103b600a84191da21a5a074c9a1021502ce00a80839ca603c2039cc2f002a1a2c3a3803900e651742fd86ef008101ce01c8c2f002a1a2c14886cf00e617148054073985e00e43a380152826350c0238c2f007201cc10f913b002a13142ce4073802a00e401540419a86011a015c0b30b4500460088015005616740028072805700546178a8d0cc10046008812901d10046074838d185e44ec008944704862b9408d4011922603a4617913b0d1600ac466945d0bf6172404182e10852469c9ce8a8d028a25a45ba80410021020e1c6829f054e0964027939d10f100ae48980e9071a1cd461780150d1600aca4e811b01da09640a3949d043e0e34617868b15b6020c56240ed985e03a4489802b293a046c345812f185e03a4a4e811b043e0e3439a913b002a1a2c37c80ed028f05d408c81239a2e2c7a015c21f071a30bc89d80150df20b841408b830de61b9c3789413024603b41ed850d028a2d5c4b4802b16e903b65c186f10dce03b456e4123871a30bc4f2811b01db528456240e9985e0584a0980ed01d22124075c70f163d03a60b08c2f0d1617d41c680e9024603a4617868b02c2028ca0985f5002a310c0a38185077e4dc4075418581662b6c0414147988600540ba84a481d330bc0b094130e6a1be40a380e907be356a074c2ff1f3e1a2c61785f5185606140748386830b30bc345812f0be9051e17f8c2f0d1605840a385f481db30bc1c6913b01da090c17f8c0481db1a2c61780a328260e3489d80ed288e07fc1c08ac507b618b2076cc2f0d1617d4a09873522761be47cf82ff0e2e2f2c0768dc682cf244c18141618b8a0e3437883571ed230bc00a868b0df202ac3678e93151617ec2408fae824b143c07081bb0b2603ba08bc68b0b8e09845994115822e3272088c6e329261ca207ecb2d12e222f43e840f9a22616a4819404d802a0132077c0150d2d039663186ce81c3005427840df8a5a228a05fc9571c1e17ea056c53b0e4d022e21c80ba810f1d4c05a4081a3222f44184406d837e212a00cc0191c9d01560568e0c806f29cc07289be804700dc01182ed0a7a44ba01bc02317ce008c4a54031843a17ea011c3590e0200c401181c300aa1eac0708037010e4ab46018bf7181606240c58081155a1c7a01bc0310e02008c0e18b01027200c4380802303862c0401b813f0e3d00de0e180310e02)))) (q (q (ReplayFast.packedGroup 6 0x6c4a41400d800a055c0064013855a0da2006c14d1ae500160098bdf0d7a1be437b86fd0176001401d843f088600bc00681d10a0e380c213930d008200a4013801d1be638ec3af81311baa274c52f8327041a068a017c03f00762f7c24d802e807f001400980bb007610e474a86fb0dee220437e85071ada04dc47c8e48807700145ef86f70df61bf401d849b1d2a339c09b88f919f900ee00280bb00261be437b86fb0816340c2188b6f1a0e141c3af4005800a015c68640058026001401d850717be004c24d873f0dba2584023403b8026001401d873f0dba518427c85b1008d0016002802f81761be437d840b005e00fa002c005017600fc02bc6fb005f004c37b85b1005d001623480070df21bec37e80051c5e121469f888504e609ec1158dd6800b2f7c24d86f70df61be459f8005002600be27d853e800b11a40098bdf000e1cfc36e8e35093611cc24280c51d32351c01794110a8200145678a1303061512009cbdf0e7e1be436b86fb0dba01d405d806f0102004c286803f081611cc24d855f013900fe5db843f087239ba009c08100ba1cfc3b4801280771be437d840b0b3e39da009c085010201bc05d805d00ea2f7c39f86f90df61b74009803b0d8600fc1f1855f00ae39dc036847707ea28c2036c08517be01d405d8081002600ec361805d00de00fc37c86f7035d015e02b80ba807f02ec35e84290bfa00fc02bc43f1d2a04dc6b5403f818a015c37b86fd1d5e01b4731833706c100ee03f807c80270214040806f00ea2f7c35e80070e7e1be43a086fb0e7a102c24283db08d22f8c59785df0076021c01f8d471ae60da400982a9159636e2043cddd1d2a3572042c081017601d45ef80070df21d0437d8e350872110c0208e2f1c7a102c1ed83ab1b96126c01d803e8103051402e406f80ba01bc0a28ea880df001c71c80bb00ea1be437d843f0872110c73d8e8d1d66102c24283ab08d235240f18dde80bb01cc0408dad1ca201d45ef86f90df601bc02e849b0816167c723405d817606e40038e25018a015c39f86f90e821bdc37d873d0a7e04e427e81272552067c72484351c8e102c239846900ba4e547259277055249cc3c0406f8176020403980750df21bec727843f0872391c724806f02b1020603a8073000e389437c86fb027e393c05d843f0872110c7238e49001a102c1d5846900ba078c6e74079887e02ea03ac0750e7e1bdc37d8145027a04dc68685bb19ce2f74276888080eb344439f86f70dfa33f403a8d0d00f213b45ee8ce7026633b42dd85a915fd01e603a8cfd0e02344439f807919ce3624a61809880f301d46868cfd0e0203cc5ee8b7109de009c2138d0680eb33f438080070e7e1d0437b86fb0dfa04e409f8ce7263e01d48fc81ab1226271203ac6fd0dee1be415986fb1622001c98f8ce70e7e1d0429980bb0cc60fd44e28d0328d606c2020c00719f210fc715403f81761bec0208aa0801b1cfc3a0873d017601fc72c8d3109da014c5ee816e800f001c03a80852661001e00680bb01121be437b86fd000e194c31a8d151d72034c70780691cfe006c00e8f1508563804748860508622dd475583b502ae3952003c095001a1be436d86d70dee1bf4314827f000e345431e8913023e0894a1e8cf0800f034c034801d000d003601f80890db61b5c06d8095085a0034253811f0d8e153c314400d8df200fc04480950dee258437d80bb1cb201fc03e853f093618f439f873d17d627d436d867701b601d400686fd076a051472a403f812a00fa02ece47090a34d201fc03f01761be437d805d081611a403c8485110a353203cc6f90df6102c234803f017610ec24288851a7d017602e8079013500fe37c86fd04e6089401f407f888610fc73f407d9cee1104755407980f24db46834079886610ec681403f80f209cc05d80890df21bdc37e8095007e01f431e86c7122609fca1e8e5915f2023203ec273012a01f201fc0950176022437c86f7085a18d47488d4d248a2adc01f8d1480f309cc03c82bf18c501f637c86fd1bc6021c040407980fa02ec044873f0df21bec39e807908162fac03f809f0876383c67a827919e101e603e80bb01121cfc39e807901462fac03f8433013d028e37c86f70df6244c472409f813e09e404a8e1e813f02546f1407f9bae09e470a40799baa09e4708407580ea005c03c80210ffe4022006c0850db61b5c37b8081023e0bac162800d00fd026637b86fd01322bfa04ec6f702cd026637b86fd171216144ae40958df21bdca3c408f87ea02ea046ccf108823752044c1290112047c5ef4089810a1bf437b836112d21be41128dcf11e2032491480b50746390a042c9651829020637c86f70dfa0cea03fc2b91d710066276813509fa0062039c6f70dfa25a2037c05317e5018e55893c480bf15d4042404d860a210a020c52109e1002e0ab800a8077177c0cd4011802a1984001c0410c9a008c01d801100062e7400a868300be2a342d1403b80061a0c01d898909f22072020c64d11a6000c32680150d062e7402680630dca1b8c38885f30082168c2b68fae80c719340018b9d0022005434187290e4e0ff431085a300bf02dc5ed80e4809b45c420a859c800719344698003002219343418a8d0076017c4dd842d017e4f4c9769229002a02ec07e801500b201341d194b880bf193400180110b8e) (q (ReplayFast.packedGroup 6 0x2c7c7a88531006602743b4400180023b4408f8ebe808b2afc25140058132001446740238d920642003ce53000e281454e800780962c7c01180451ea214f47a191e30e1e003400383b900d217bc2168093812602f47818079220502f60e9811f1e09024e87e8f01011643ea034cb1f1ea2001c7a1870f0a7a008c00683b9017a05dc24d840b0b3e43f4780808b085a43ea033cef321b2022c03c90d719fe4352022cb1f008a04cc0de406380a22fe451f40518b02161c52b404b801a008c5214045963e032c05e8007001a008c19283210e8e1bcc37382fd25263d0c70d80451486008c0068bef0eae28ec49489e9148e0a644fd4045803231cc7034007963e012c00380d524ce01a402283210dce3d0c4f7404b86be2c7a006cb1f06be012c033806307161cd4049872901320fb48f18b1f05f20e2c1af831d1f6a0144025813b00c6454c01193ef042a07e40068b851c2e02c416881090221024e02584830902024a025cb1f00c60d7c8f18b1f05f20e2c1af831d1f6a014403187350046128c7d8800305962e0c0259463035a046468b413ba3722c7a09ccb1f029e102a033cb1f06be2c7c0318b57163e0be4033870f0859019e39a807c80c72c7c031872502723ed2031cb1f00460d7c031405f963e017c03384a2826b2c7c3258fe70859018e3548fb5026a04cc8fc806280970be41c5831d0046012c09d4157800e2c7a0aacb1f20da41dc04580071dbd054e0a985712971054e2b894ba820b5064082414f8006128a07bcb1f01ce03dca2d89a30f2901eea11810c80ef01dc03d412982521f820a5c6f3039620f48bf41479df2438408f90e6828701040a1410781ce041a060c04101ce0304080414382fe03da093c1150b0e2652080c46101ed034e22580d281c724e427140c181c611840bf4013963e2c3c54a8041096a14b458b8143266a44f4a0c8101024e50bc46d91510182004c53d4101961e236c2968548802704040208012828b26d44d589a9134e21f44dc41438a5a20940018571180105062ed8b1e827f0314268407b80f603da086c10d0b7504be07380f711a2473a069c0d31bce39f455440ad818a023c41840158c662c7c00a870f015904ae8ef80350253079405341078082037a00ac1291eb61d5c0948015020d04a60928015025203a44b8412980062fea092c03f1281044662184aa807f1af400a803f0222128c20181948167039c02084e4802b0054a5e8083807e250200ac015297a03a404140978166025a05dc4450175047e21a80ba8237145c05d41178a3a02ea088c63f017504362a085a4820315042d040ff8a821fd200cc561003103de2b280188167117400c40ab8aa6006204ec595003102360b9801880c315bc00c40418ad60062019c569003100c67f68040803b14e403040178e0200ca009c5a3254e1682005d3d10119002639a809c800f471c07b800702022d2400586c30d9a453c934801b002e0074022800900262364a2184e70a5e3ebca0f4013a38e03dc00381011692002c36186cd24d2453c00d80450012090c9228003006202ec35e80ab0832004c28989af09e2126c2cf80b2802741ac88b909b219e3e443058012815729644db8a3707ea144c5f24083a96e2982018c18f02824a4a004d2450e4a055429d85350a7a090c05d80030d7a00c4004808312e202ec428841921763dec86f90ed0562182c1b44083822a26c45178a4108ce0fd430290de806302ec0018083150e0ee4521803101fe280451780ab148103fe20c8970806300c460690fa80170354005834b0e521cbc373814f0a7a499c190808280170404a5e800301fe002c29e80bb0c6e2fea085c419017502fe51d89e9017e2752084cdb7045d04064c4815708d9001e0a1800701ff050439740078d0e03dc8e380030c961b0c366914f24d22d2405d92450036005c02280a3054e0e9403780390772050c02480ff000e126c08084f10a261e7c8308f87218e07c484b4101877204240808a2e8213444487e9061212e1f6c88141018a3a28fa003d1c7169203fc1dc800681ff02ec18b8ba716564dd45404007a48a167c003910120be424c87d81b71f0503f64ee834d139103de389835d030d03d6377844c81df1fbc19640b38166432a076c6870c8903a631b80ba81cf12dc00c40e597a602ea070d4a51131037e2af801881a70fc405d40ab87ea02aa062c513017502fe1858165125203dc25884af00321ac452340b3a0c609ec7c540aba1aa430c1e6902c81471d0c5d24005800a2a9204fc0050365027600280e681230014048409b800a03d204cc00508e902560028504811b00140c04089800a3202043c00516b102160028b4281030014448407f800a1f7203ec0051bb501d6002941680e700149d5406f800a02aa036c0050601019e002887a80bb0014101405b800a49ea02bc00522e5013600286f480832a7c37991b510be15e45e091da807f18e405d403b87e602ea017c00500b500665e18a4e801b17540128267060a01340338256800f102c2cf90c2800b001c0a08004800f01cc05d8007000a00347248431238e391a006c0051f5600640024007800a03549348005000e1cfc37c87410e7a1bf49228069054e011401d815702a600346ee8d47005e36e201dc6f70dfa25a439e80070e820a9c002873f0df21bf47278dcf033e34d40aa8dad005f) (ReplayFast.packedGroup 6 0x51c01c848108e6011c879811101bd00e66008157085a051c09f812102723ebc02240338afe161c01985ba805b07440bb40298142231a012c15300262dea010c0211dee01e486f402183a6022c77a401b81a204fc72692671d2d000606a8000801b03142784005869601340648041005900060008013015e00940a081308003019401e800d01b2009400d80390d861b24025838f023a0014000896d188500160128021003620541338672800300e400894ab00520014214809301b200f400684a100960e3c012801b023a033c02b80010d2d015e01c80d9007a003403280050022012c036813f071a0894058837900ae4bc4095824480af00f4025838f06f200e4014800508520044a55838d001a036403286c3094201b409f8225019e036c319873500ba04ac02b8bcf022e0aec7af80c30289015e52b8c3113bd012e01c80650052004436480cf01b2128406d803d001a1cd405780b1004a006c09180ed00962b1457a826704da50bc03680ab00b5012e0308c4280730194002865100ca00f4014800501b202bc012802100363a7c01c80cf009617e43a1818909463f7402b9455011a04340ac85010d55015e01c801b0042009474f804b0bf21d0c002803d00ca06242518fdd0e8a01cc014801b158a2bd40048159024247e2025c03d00ca006c01080251d3e17b402f8c0100e600a400d8021007a2b6c0fc8025015e19047ee80650e6a036448e890b285e015c0b9804b00d501ce48a8c4280db02bc0ac812100d705849e0403980722f42032c025015e058c0ac8121026100f601e8061824201b2020c11f018d00f601e801101323004002801101621ae405780d90052010400981531fba043424e80e708122a6c0728100808302bc05883b700520014214849d17a202d201ec029000a10a405880af076e009401e817901fe018454d94ab016900f601280af026200a4002842901b2004c0b494ab019e243c0c54005800a059c01cc49d1801001603280390e8a01ac0a781670052008400d800515b601041c082670d1d001601c874302ce128c7ee8005007a00d2036c12b027d0016035814f0052006c207800500ca024c01c873700da290a002c0390e8a1d0c39b806b029e0084012801b1306059c07580b10052109c9d480db019e128c7ee84ff012a01cc04e806d014a021c002867880cb03ac313813e807300e401ec06b0256053c0b38858807300f40148dbd00d6053c05780392956004c022c1530fc100e601e80af01b6033c02281a90072507a022c03d00d6310c0498a4318861bcc0a78021004a006c4c18167015e02c4014800d044a03340b881ff17062474a29874700ca242c7ee8044819b02c430886c50d6d03260e980791dd9013677590cb0116433201ec025015e04c4014801b004200944c180eb188639e40268adb00d6053c00994ab007a02d65218092807b004c014801b004200944c180eb188639e40268adb00ae016c199806b029e059c06c80af016205bc5ca8179023a03341738c010306389c05a82cd007a22bc54b40b5816a23c448b8f97019105be0b3850702de30020c5cc430126033c01e8137000103f607e8a00801717bc00541898d0a1a24328403180622c7a0c3c86b163d00b60168b1e818f031c58f418597fe2c7a0aec15d163d056e0ad8b1e8307507458f41819e862c7a0bfd31d163d05f646a8b1e82f7207458f41778fe62c7a0baca9f163d05ce4968b1e82e3323458f416fa3b62c7a0b4cfe7163d059e4c48b1e82cb1cbc58f41638e4e2c7a0b0c723163d05663888b1e829f192458f414b8e4a2c7a09fc72b163d04ee29b8b1e82570d7458f41198eb200ea088c5870b0628fa084ca8d163d038e0a980e701c602ca07ec70101f902f638080bc81df25043aa803a817f2724520820d136102de58f853b02a60e3434584050d1a069c00d8217017d00760778b1f0ae214dc32880130132358403d810d15d200bc00e80b7025641542f381f9167103be58f85710a6e034e009812881832c7c00985370ae2235439789b3029201ea035d4a3163d013e58f8153071a022439a84e90026139427586f3097212ec690840f009e01ac0d8814b23f23a7412c861a8103016c040829c80832b6c12e87c680072c7c02080e709c61004a2d896301661a2c001913b042e192405f80c10b12097c8ae8db105c502fe1c6880a813741e4770808b20dd01a629d8b1e807752e404c8b1f00760444516806914c201c450889d5017e15d404d89bf01a628ec077810881a72c7c0348a610222034c51640ef963e01a45308111145a28441fb85e124a227a2069c0ef13a900ee58f806914c20444516809913aa02fc01d8031147500ee58f806914c20444516803b0132275405f8a6f0b8249448ed89e90afe0bc4069809d148e1c3409f4069963e01a450841119422126c0b8410994d21d8c4c48940817f2c7c185810914760fdc92880be82132c7c077c5710a6e004c5238a110ec6250401d898914d2494438485bf14220c2c0b289e905e217844df806f148603a42ee80ef10cd03d60a9801319fe2b62072cb1f24a2004c0848c130a6e03d432888d51272039207acb1f0ae2522c33e93151a2e03d450d858904ce0e5a084cb1f0ae214dc00986d900f6056c0a680b281af074408640cb826e02ca05ec0d713b5026658f835f000d01a600181708097))) (q (ReplayFast.packedGroup 6 0x2404c801b02a60054037822502ce03d400980b30d7e02e40aa812700361b0c005800d00750026002849b0036005c012801b02a6005400980a70012035c0714009814e004c013802c800b054c00a80990006001403f8019180200a45e6801b02a6005400b8651013200140708003009e043c1c680890b9e006403f80330e6a004c03d80a7010a0cfc0978009053900560018735002200140b580b6800301a40a9801f009213ac0008e0c8007005c001400b9dc641c4045907a80070064034800302c603ac07a81530dca138c00585a70772004c0118015003a0c5c5d3811b2245007607c910e8007002c52180130006308a005c00b0736006401b80308017002c00e802e80170ee4017813b00620084015801f002a002c784910f0116441a018c13b0ae200c42dd402f802600bc5c68a00805f000c003c069000d008e2d19139008d001e0a981630dca00dc27240038772004c00d803302a6000c27184eb0dd61bcc03e802a800700bc01180131cb2006c0a9803301320ee4003889d00ea048c01a80e700ee02cc0ba888d02060e5c0a1800301f500d635f80511e0e44340459104805f15c409d801d0b7600bc01e800b006300d49db400b82760ee42b881130066026402084db00a601d42dd800b006204b401f40418022126c048403f806215c402081030026026409d8029000a2ba407b80e1021a0d1c60a8080807b00dc0be402f82760ee401087bf0057007c04940218276004c72c84270972473a00ec13b0049003e00b94b4801b1d64006801713b1003604c875913861d6400680450bb217f432882f10e0601142df800f111e1fc401585d906160c9c34f8691141626ac45d804b19ee0082007c00d0036011417884ad001e27fc0a984e509c603cc1f7803910e21fb4017400f801a01142578a01003a18140078867007a00e63199324803b16fc04786330bba21bc438882110821fb401f84cb017500363ac801d0c0a01142df82f1064e1c0c0218751001a223c42384f50071003600689ff095e00e2006c013140212cc01b800d0165010e178870300861fc401040438eb2007430080450e060bc42df888f095a1f9402180f3009a27fc8ef8ccc809b1f9417887030b7e223c02184cd099620ea01ec01315e100763ac804505e20c9c00e89ff015a00e6500830b0079007602280e90b7e0bc438180131402042c30488750ee60072015c04505e21c0c01c820d0fd21f8c43687ef23c218043a6802a809719ec3988e85071a098402586ef0de21b8c545809e809749e44ad8e8504c248a43788a50808b1a643ac8a0700222502007c00f0325001e0af80068087003c46f404182a2001a01fc00f117d00f631080068073003c42a4037826e001a019c161000d00be00783108057003c1954021801e0cb200ec00f065d006e0a58006803304f400340178256001a002c00705ce01a40a98941002e18cc00c801b09d6053401080048037001c00c801700d2054c009812b013232c400d8ae90bd610040bd802b0062471c0148c130292048c059801d072d00ae586801a805301a40a9801300f6129c07380770002286a00dc0990172005c04c8cb11282006c010c755006d006e003801900d2054c173904d2096022c0af8edc8033004c72c8007002e01a4095801312c21e2c0b0815309c61bcc03e4017800e005c03480ca802f001c4a0806902a60264600817d030a03040a686e501d6089427180f5007e065c04d400f8696001e003800d80e252ba003c169001e00e400b800d02ca4984007803d02d210b40bf80070036006408580290022055c24d84a100420374069840a805326dc50482d71281006e00780412179006601d81690319001e006816524c2003c01e8169085a001c00c90bb0ba2004411280bf20a50066007803d02d210b4874813f0dca05fc00c803a801f00f40b4842d02fe003401d800701fa010c085800f03021b9400b80fd0036031402581530251006e89080198066161c2db91f90031005e2d985af02b9003e07e8043021610b4078811b0b0a005c0149103213644841948f6d005627646318e45192100360bf81690076001c01e800d01fa010c077801102ca04d409f804502161b9c007801b009603140479473222d006e077813f000e00ec0b4803d001a059409a86e7001e054c191813302b5003e02180fd021603c408d8585224200a42d19103039a4ba4521400d807a05a4006924502ae003c01c81650ca21a2c00d815b24d2028a007c9571c1e04fc0b286e301521942006c03d02d210b4010800d002200e425080dd00de0132006c03d02ca05a42168021001a194435185e5038a015c60a942b07c248a4017800e80af00f40b4842d0042003449581650ca205b48d685ef0d460a9c1c6804d8772290c033400f8076003c52190dc809702f44ff4045940e27341a689e0804300840a3404183a6022c85c91c71dd100e602089ef007101060ab8039807201040088167027e04842168021020a00e40208167085a008409f86e5090211cc02380df033a014477d808b21d1010601e800d807210b42518021032211cc2428045001a010408a8083009619442f281c50ce22c0c34990ed01163bfa025d0f11efe43ac0ef8efc808b008420181250ca243ac0458efc8083003463b8117192900e601c803d81d604fa01ccc01027e1b940ab803b085a) (q (ReplayFast.packedGroup 2 0x16006870b05e216fc43986070eb2105c50092050066006c25684b10a1a0274a5d40038daa0bc40564001979e001c00d81530006007c000805509d5000e00d8153002a02640018013000a059c03780f50012002c00b80e709c6008c0018107012e24f200bc099044a006c35f80b900c60552005c0050006) (ReplayFast.packedGroup 1 0x26408c805901de061c504800101de00ec00894b68003000401d800f0daa000c01d800502120632002c0e9011e00ec00288690071)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41084 : (runProg 6 (evenMask 217) (s41084,get4 s41084 0) p41084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h75 h76 h84 h96 h100 h103 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s41084 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7364,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5635 u96 96),Z1746,Z1746⟩,⟨Z2620,Z6442,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3809,Z7584,Z268⟩,⟨Z1103,(R Z5221 u127 127),Z1103,Z1103⟩,⟨(R u104 Z1961 104),(R Z5773 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2807 126),Z6624,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4624,Z7775,(R u76 Z469 76)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2228 75),Z5996,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u57 Z3022 57),Z6848,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z651,Z5019,Z651,Z651⟩,⟨Z1495,(R Z5517 u96 96),Z1495,Z1495⟩,⟨Z2402,Z6236,Z2402,Z2402⟩,⟨Z3372,Z7000,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,Z7446,(R u65 Z29 65)⟩,⟨Z910,(R (R (R Z5135 u20 20) u84 84) u100 100),Z910,Z910⟩,⟨Z1790,(R (R Z5652 u96 96) u127 127),Z1790,Z1790⟩,⟨Z2657,Z6488,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),Z3898,Z7629,(R u7 Z309 7)⟩,⟨Z1125,(R Z5256 u100 100),Z1125,Z1125⟩,⟨(R u104 Z2076 104),(R Z5815 u127 127),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2839,Z6666,Z2839,Z2839⟩⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R (R Z4911 u20 20) u84 84),Z7827,(R u76 (R u75 Z522 75) 76)⟩,⟨Z1338,(R Z5414 u127 127),Z1338,Z1338⟩,⟨Z2256,Z6040,Z2256,Z2256⟩,⟨Z3091,Z6887,Z3091,Z3091⟩⟩,⟨⟨Z692,(R Z5053 u127 127),Z692,Z692⟩,⟨Z1557,Z5562,Z1557,Z1557⟩,⟨(R (R Z2451 u103 103) u127 127),Z6294,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3445,Z7064,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7502,(R u1 Z45 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5159 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1834,(R Z5689 u100 100),Z1834,Z1834⟩,⟨Z2680,Z6532,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7696,(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),(R Z5846 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z2887 64),Z6716,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4951 u127 127),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨(R u75 Z1384 75),(R Z5434 u96 96),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2295,Z6076,Z2295,Z2295⟩,⟨(R u126 Z3206 126),Z6922,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5073 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),(R (R Z5591 u96 96) u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2512 57),Z6348,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3500,Z7130,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,Z7535,(R Z163 u12 12)⟩,⟨Z1058,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1058,Z1058⟩,⟨(R Z1920 u103 103),Z5734,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6580,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4392,Z7744,(R u75 (R u65 Z415 65) 75)⟩,⟨Z1212,(R Z5345 u96 96),Z1212,Z1212⟩,⟨Z2180,(R Z5872 u127 127),Z2180,Z2180⟩,⟨(R u121 Z2954 121),Z6804,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z609,(R Z4983 u96 96),Z609,Z609⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5487 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2344,Z6128,Z2344,Z2344⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6956,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5096 u20 20) u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5615 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6392,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3550,Z7301,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3612,Z7384,(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z5122 u20 20) u84 84) u96 96),Z859,Z859⟩,⟨Z1758,(R Z5640 u96 96),Z1758,Z1758⟩,⟨Z2637,Z6452,Z2637,Z2637⟩⟩,⟨⟨Z288,Z3825,Z7591,Z288⟩,⟨Z1107,Z5231,Z1107,Z1107⟩,⟨(R u104 Z1966 104),(R Z5787 u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2815 126),Z6638,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z476,(R Z4648 u127 127),Z7781,Z476⟩,⟨Z1282,Z5388,Z1282,Z1282⟩,⟨(R u75 Z2234 75),Z6004,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u57 Z3032 57),Z6854,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z657,Z5031,Z657,Z657⟩,⟨Z1499,(R Z5522 u100 100),Z1499,Z1499⟩,⟨Z2415,Z6248,Z2415,Z2415⟩,⟨Z3378,Z7007,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,Z7451,(R u65 Z33 65)⟩,⟨(R Z914 u84 84),(R (R Z5142 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5665 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2661,Z6500,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),Z4059,Z7643,(R u7 Z316 7)⟩,⟨Z1129,Z5263,Z1129,Z1129⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5822 u127 127),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z2851,Z6690,Z2851,Z2851⟩⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R (R (R Z4920 u20 20) u84 84) u127 127),Z7838,(R u76 (R u75 Z529 75) 76)⟩,⟨Z1346,(R Z5419 u100 100),Z1346,Z1346⟩,⟨(R Z2267 u12 12),Z6048,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3119 u128 128),Z6891,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z700,(R (R Z5058 u20 20) u84 84),Z700,Z700⟩,⟨Z1566,(R Z5576 u127 127),Z1566,Z1566⟩,⟨Z2461,Z6306,Z2461,Z2461⟩,⟨Z3454,Z7074,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,Z7513,(R u65 Z65 65)⟩,⟨Z1023,(R (R Z5165 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1876,(R Z5696 u100 100),Z1876,Z1876⟩,⟨Z2694,Z6542,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z361 71),Z4256,Z7703,(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R Z5312 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z5852 u127 127),Z2136,Z2136⟩,⟨(R u104 Z2916 104),Z6732,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u76 Z584 76),Z4964,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,(R Z5438 u96 96),Z1389,Z1389⟩,⟨(R (R Z2319 u46 46) u61 61),Z6090,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6926,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5079 u20 20) u84 84),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u64 Z1615 64),(R (R (R Z5597 u96 96) u100 100) u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2541 121),Z6356,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3506,Z7139,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z3776,Z7543,(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1070,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1070,Z1070⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2757,Z6594,Z2757,Z2757⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z4416,Z7751,(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1231 u84 84),(R Z5350 u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2187,Z5960,Z2187,Z2187⟩,⟨(R u121 Z2958 121),Z6829,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z623,(R Z4988 u96 96),Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5504,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z6136,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,Z6973,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1703 65),(R Z5620 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6404,Z2596,Z2596⟩,⟨Z3568,Z7316,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,Z7413,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u100 100),(R Z5644 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2646,Z6462,Z2646,Z2646⟩⟩,⟨⟨Z295,Z3837,Z7596,Z295⟩,⟨Z1113,(R Z5240 u96 96),Z1113,Z1113⟩,⟨(R u7 Z1992 7),Z5796,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2825,Z6646,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z480 76),(R Z4707 u127 127),Z7793,(R u76 Z480 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5396 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2243,Z6018,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z6861,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5040,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),(R Z5529 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2426,Z6264,Z2426,Z2426⟩,⟨Z3386,Z7018,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3674,Z7457,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R (R Z5149 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1820,(R Z5672 u100 100),Z1820,Z1820⟩,⟨Z2665,Z6508,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4107,Z7669,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5279,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5831 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6700,Z2864,Z2864⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4931,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R Z1367 u11 11),Z5424,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨Z2274,Z6058,Z2274,Z2274⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6895,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z704,(R (R Z5064 u20 20) u84 84),Z704,Z704⟩,⟨Z1579,Z5581,Z1579,Z1579⟩,⟨(R u104 Z2485 104),Z6318,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3469,Z7087,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3733,Z7522,(R u65 Z69 65)⟩,⟨Z1046,(R (R Z5172 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1893,(R (R Z5701 u100 100) u127 127),Z1893,Z1893⟩,⟨(R (R Z2715 u84 84) u100 100),Z6558,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z365 71),Z4291,Z7716,(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5320,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5862 u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z6764,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z588 76),Z4968,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1401,(R (R Z5442 u96 96) u127 127),Z1401,Z1401⟩,⟨Z2326,Z6098,Z2326,Z2326⟩,⟨Z3231,Z6937,Z3231,Z3231⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5085 u20 20) u84 84),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u64 Z1626 64),(R Z5604 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2548 121),Z6366,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z7149,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3783,Z7551,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1075,(R (R Z5190 u20 20) u84 84),Z1075,Z1075⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5752 u127 127),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2766,Z6604,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z431 65),(R Z4440 u96 96),Z7757,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5356 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨(R u121 Z2962 121),Z6837,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z632,(R Z4993 u100 100),Z632,Z632⟩,⟨Z1475,(R (R Z5509 u96 96) u100 100),Z1475,Z1475⟩,⟨(R u126 Z2386 126),Z6146,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5108 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1723,(R Z5625 u96 96),Z1723,Z1723⟩,⟨Z2605,Z6416,Z2605,Z2605⟩,⟨Z3574,Z7339,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z7437,(R u65 Z21 65)⟩,⟨Z899,(R (R (R Z5131 u20 20) u84 84) u100 100),Z899,Z899⟩,⟨Z1773,(R Z5648 u96 96),Z1773,Z1773⟩,⟨Z2651,Z6472,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z3866,Z7603,(R u7 Z304 7)⟩,⟨Z1119,(R Z5245 u96 96),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5801 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2830,Z6658,Z2830,Z2830⟩⟩,⟨⟨Z484,(R (R Z4905 u20 20) u84 84),Z7801,Z484⟩,⟨Z1322,(R Z5402 u127 127),Z1322,Z1322⟩,⟨Z2248,Z6028,Z2248,Z2248⟩,⟨(R u121 Z3060 121),Z6878,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,(R Z5046 u127 127),Z683,Z683⟩,⟨Z1553,Z5544,Z1553,Z1553⟩,⟨Z2434,Z6284,Z2434,Z2434⟩,⟨Z3413,Z7058,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7475,(R u1 Z41 1)⟩,⟨Z956,(R (R Z5155 u20 20) u84 84),Z956,Z956⟩,⟨Z1827,(R (R Z5679 u100 100) u127 127),Z1827,Z1827⟩,⟨Z2672,Z6522,Z2672,Z2672⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R (R Z4139 u20 20) u84 84) u96 96),Z7689,(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R u7 Z1146 7),(R Z5297 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R Z5837 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6710,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z4936 u127 127),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨(R u75 Z1375 75),Z5429,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u76 Z2281 76),Z6068,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3198 126),Z6900,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5069 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5587 u96 96) u100 100),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u104 Z2498 104),Z6334,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3473,Z7106,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,Z7528,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R (R Z5178 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1902,(R (R Z5707 u100 100) u127 127),Z1902,Z1902⟩,⟨Z2719,Z6568,Z2719,Z2719⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4344,Z7737,(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1203 u20 20),(R (R Z5340 u96 96) u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,(R Z5868 u127 127),Z2164,Z2164⟩,⟨(R u121 Z2950 121),Z6783,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4978 u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1423 76),(R Z5472 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2334,Z6110,Z2334,Z2334⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6949,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z774,(R (R (R Z5089 u20 20) u84 84) u96 96),Z774,Z774⟩,⟨(R u1 Z1672 1),(R Z5610 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6376,Z2560,Z2560⟩,⟨Z3545,Z7297,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,Z7562,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,Z5198,Z1082,Z1082⟩,⟨(R u104 Z1954 104),Z5759,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2771,Z6616,Z2771,Z2771⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4467 u96 96) u127 127),Z7768,(R Z461 u12 12)⟩,⟨(R u121 Z1268 121),Z5373,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2220,Z5986,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6844,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,(R Z5000 u100 100),Z646,Z646⟩,⟨Z1481,(R Z5513 u96 96),Z1481,Z1481⟩,⟨(R u126 Z2393 126),Z6162,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,Z6993,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5113 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R (R Z5631 u96 96) u127 127),Z1734,Z1734⟩,⟨Z2611,Z6424,Z2611,Z2611⟩,⟨Z3589,Z7355,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3606,Z7366,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5636 u96 96),Z1755,Z1755⟩,⟨Z2623,Z6444,Z2623,Z2623⟩⟩,⟨⟨Z269,Z3818,Z7588,Z269⟩,⟨Z1104,(R Z5222 u96 96),Z1104,Z1104⟩,⟨(R u104 Z1962 104),Z5777,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2809 126),Z6626,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4632,Z7778,(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5381 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2230 75),Z5998,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u57 Z3029 57),Z6849,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z652,(R Z5020 u127 127),Z652,Z652⟩,⟨Z1496,(R Z5518 u96 96),Z1496,Z1496⟩,⟨Z2404,Z6238,Z2404,Z2404⟩,⟨Z3373,Z7001,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,Z7447,(R u65 Z30 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5136 u20 20) u84 84) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1791,(R Z5656 u100 100),Z1791,Z1791⟩,⟨Z2658,Z6492,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z312 7),Z3914,Z7634,(R u7 Z312 7)⟩,⟨Z1126,(R (R Z5257 u100 100) u127 127),Z1126,Z1126⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5816 u127 127),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z2848,Z6668,Z2848,Z2848⟩⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R (R Z4914 u20 20) u84 84),Z7828,(R u76 (R u75 Z523 75) 76)⟩,⟨Z1339,(R Z5416 u127 127),Z1339,Z1339⟩,⟨Z2259,Z6042,Z2259,Z2259⟩,⟨Z3106,Z6888,Z3106,Z3106⟩⟩,⟨⟨Z693,(R Z5055 u127 127),Z693,Z693⟩,⟨Z1560,(R Z5565 u127 127),Z1560,Z1560⟩,⟨(R (R Z2452 u103 103) u127 127),Z6296,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3446,Z7068,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3715,Z7503,(R u65 Z62 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5162 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1838,(R Z5691 u100 100),Z1838,Z1838⟩,⟨Z2683,Z6534,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4188 u20 20) u84 84) u127 127),Z7697,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5306 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z5848,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2910 104),Z6721,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u76 (R u75 Z581 75) 76),Z4952,(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1385,(R Z5435 u96 96),Z1385,Z1385⟩,⟨Z2310,Z6078,Z2310,Z2310⟩,⟨(R u126 Z3207 126),Z6923,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1611,(R (R Z5592 u96 96) u100 100),Z1611,Z1611⟩,⟨(R u57 Z2518 57),Z6350,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7133,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,Z7539,(R Z164 u20 20)⟩,⟨Z1060,(R (R Z5183 u20 20) u84 84),Z1060,Z1060⟩,⟨(R Z1921 u103 103),Z5736,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R Z2745 u61 61),Z6586,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4395,Z7746,(R u65 Z418 65)⟩,⟨Z1224,(R Z5346 u96 96),Z1224,Z1224⟩,⟨Z2183,Z5954,Z2183,Z2183⟩,⟨(R u121 Z2955 121),Z6805,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z615,(R Z4984 u96 96),Z615,Z615⟩,⟨Z1447,(R Z5493 u127 127),Z1447,Z1447⟩,⟨Z2345,Z6130,Z2345,Z2345⟩,⟨(R u64 (R u62 Z3279 62) 64),Z6957,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5097 u20 20) u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1698 65),(R (R Z5616 u96 96) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6394,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3563,Z7303,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,Z7394,(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z5123 u20 20) u84 84) u96 96),Z864,Z864⟩,⟨(R Z1759 u100 100),(R Z5641 u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2642,Z6454,Z2642,Z2642⟩⟩,⟨⟨Z291,Z3830,Z7593,Z291⟩,⟨Z1108,(R Z5234 u127 127),Z1108,Z1108⟩,⟨Z1968,(R Z5788 u127 127),Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6640,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4651,Z7783,(R u76 Z477 76)⟩,⟨Z1288,(R Z5389 u127 127),Z1288,Z1288⟩,⟨(R u75 Z2235 75),Z6008,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u57 Z3033 57),Z6855,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z663,Z5032,Z663,Z663⟩,⟨(R u126 Z1533 126),(R Z5524 u100 100),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2417,Z6252,Z2417,Z2417⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3668,Z7452,(R (R u65 Z34 65) u67 67)⟩,⟨Z915,(R (R Z5146 u20 20) u84 84),Z915,Z915⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5668 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2662,Z6502,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z317 7),Z4064,Z7650,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5267 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5827 u127 127),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z2852,Z6694,Z2852,Z2852⟩⟩,⟨⟨(R u75 Z531 75),Z4923,Z7849,(R u75 Z531 75)⟩,⟨Z1363,Z5421,Z1363,Z1363⟩,⟨Z2269,Z6052,Z2269,Z2269⟩,⟨(R Z3120 u128 128),Z6892,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z701,(R (R (R Z5060 u20 20) u84 84) u96 96),Z701,Z701⟩,⟨Z1568,Z5577,Z1568,Z1568⟩,⟨(R u64 Z2464 64),Z6308,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3455,Z7075,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,Z7515,(R u65 Z66 65)⟩,⟨Z1025,(R (R Z5167 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1879,(R (R Z5697 u100 100) u127 127),Z1879,Z1879⟩,⟨Z2697,Z6546,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z362 71),Z4259,Z7705,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5314 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,Z5858,Z2140,Z2140⟩,⟨(R u104 Z2920 104),Z6733,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4965 u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1394,(R Z5439 u96 96),Z1394,Z1394⟩,⟨(R (R Z2320 u46 46) u61 61),Z6092,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 Z3219 64),Z6928,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5081 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u64 Z1616 64),(R Z5598 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2542 121),Z6358,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3517,Z7141,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3778,Z7548,Z194⟩,⟨Z1072,(R (R Z5187 u20 20) u84 84),Z1072,Z1072⟩,⟨Z1931,(R Z5742 u127 127),Z1931,Z1931⟩,⟨Z2758,Z6596,Z2758,Z2758⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4420 u127 127),Z7752,(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5351 u96 96) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2188,Z5968,Z2188,Z2188⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z625,(R Z4989 u96 96),Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5505 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z6138,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z802 76),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u65 Z1704 65),(R Z5622 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,Z6408,Z2598,Z2598⟩,⟨Z3569,Z7322,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,Z7419,(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5127 u20 20) u84 84) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1763,(R Z5645 u96 96),Z1763,Z1763⟩,⟨Z2647,Z6464,Z2647,Z2647⟩⟩,⟨⟨Z296,Z3840,Z7597,Z296⟩,⟨Z1114,(R Z5241 u96 96),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5798,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2826,Z6648,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z481 76),(R Z4727 u127 127),Z7794,(R u76 Z481 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5397,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2244,Z6020,Z2244,Z2244⟩,⟨(R u121 Z3048 121),Z6865,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z679,(R Z5041 u127 127),Z679,Z679⟩,⟨(R u126 Z1545 126),(R Z5530 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2427,Z6268,Z2427,Z2427⟩,⟨Z3388,Z7032,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7459,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R (R Z5150 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1821,(R Z5673 u100 100),Z1821,Z1821⟩,⟨Z2666,Z6512,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4124 u20 20) u84 84),Z7674,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5284 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2872 u103 103) u127 127),Z6702,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z4932,(R u76 (R u75 Z573 75) 76),(R u76 (R u75 Z573 75) 76)⟩,⟨(R u75 Z1370 75),Z5425,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u76 Z2275 76),Z6060,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6897,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z705,(R (R Z5066 u20 20) u84 84),Z705,Z705⟩,⟨Z1590,(R Z5583 u127 127),Z1590,Z1590⟩,⟨(R u104 Z2489 104),Z6320,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3470,Z7091,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,Z7524,(R u65 Z70 65)⟩,⟨Z1047,(R (R Z5173 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1894,(R Z5702 u100 100),Z1894,Z1894⟩,⟨(R (R Z2716 u84 84) u100 100),Z6560,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z366 71),Z4299,Z7728,(R u71 Z366 71)⟩,⟨Z1177,(R Z5326 u127 127),Z1177,Z1177⟩,⟨(R (R Z2159 u46 46) u58 58),Z5864,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2947 57),Z6769,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z589 76),Z4971,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1407,(R (R Z5453 u100 100) u127 127),Z1407,Z1407⟩,⟨Z2328,Z6100,Z2328,Z2328⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6938,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5086 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1659,(R Z5606 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z6368,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3525,Z7167,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3786,Z7553,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z5754,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2767,Z6606,Z2767,Z2767⟩⟩,⟨⟨Z440,(R Z4444 u96 96),Z7763,Z440⟩,⟨(R u57 Z1242 57),(R Z5361 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u11 11),Z5980,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u121 Z2963 121),Z6839,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z635,(R Z4994 u100 100),Z635,Z635⟩,⟨Z1476,(R Z5510 u96 96),Z1476,Z1476⟩,⟨(R u126 Z2388 126),Z6154,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,Z6988,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5110 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z5628 u96 96),Z1724,Z1724⟩,⟨Z2607,Z6418,Z2607,Z2607⟩,⟨Z3575,Z7349,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z7440,(R u65 Z22 65)⟩,⟨Z907,(R (R (R Z5132 u20 20) u84 84) u100 100),Z907,Z907⟩,⟨Z1787,(R (R Z5649 u96 96) u127 127),Z1787,Z1787⟩,⟨Z2652,Z6480,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),Z3868,Z7614,(R u7 Z305 7)⟩,⟨Z1121,(R (R Z5246 u96 96) u127 127),Z1121,Z1121⟩,⟨(R u104 Z2070 104),(R Z5806 u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2832,Z6660,Z2832,Z2832⟩⟩,⟨⟨Z486,(R (R Z4906 u20 20) u84 84),Z7802,Z486⟩,⟨Z1328,(R Z5407 u127 127),Z1328,Z1328⟩,⟨Z2250,Z6030,Z2250,Z2250⟩,⟨(R Z3069 u127 127),Z6879,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z684,Z5047,Z684,Z684⟩,⟨Z1554,(R Z5550 u127 127),Z1554,Z1554⟩,⟨Z2440,Z6286,Z2440,Z2440⟩,⟨Z3415,Z7059,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7484,(R u1 Z42 1)⟩,⟨Z958,(R (R (R Z5156 u20 20) u84 84) u127 127),Z958,Z958⟩,⟨Z1828,(R Z5680 u100 100),Z1828,Z1828⟩,⟨Z2674,Z6524,Z2674,Z2674⟩⟩,⟨⟨Z334,(R (R (R Z4140 u20 20) u84 84) u96 96),Z7690,Z334⟩,⟨(R u7 Z1148 7),Z5298,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6712,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),(R Z4939 u96 96),(R u76 (R u75 Z577 75) 76),(R u76 (R u75 Z577 75) 76)⟩,⟨(R u75 Z1377 75),(R Z5430 u127 127),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u76 Z2284 76),Z6070,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3199 126),Z6917,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5070 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5588 u96 96) u100 100),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2503 u128 128),Z6340,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3489,Z7114,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,Z7529,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R Z5179 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1903,Z5715,Z1903,Z1903⟩,⟨Z2735,Z6570,Z2735,Z2735⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4368 u127 127),Z7739,(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1205 u20 20),(R Z5341 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z5869,Z2171,Z2171⟩,⟨(R u121 Z2951 121),Z6789,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,(R (R Z4979 u96 96) u100 100),Z599,Z599⟩,⟨Z1424,Z5474,Z1424,Z1424⟩,⟨Z2336,Z6112,Z2336,Z2336⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6950,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5092 u20 20) u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5611 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z6378,Z2576,Z2576⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,Z7563,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5207 u127 127),Z1088,Z1088⟩,⟨Z1955,(R Z5760 u127 127),Z1955,Z1955⟩,⟨(R u126 Z2800 126),Z6618,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4468 u96 96) u127 127),Z7769,(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),Z5375,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u75 Z2222 75),Z5988,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6845,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,(R (R Z5001 u100 100) u127 127),Z647,Z647⟩,⟨Z1484,(R Z5514 u96 96),Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z6164,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3355,Z6994,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5632 u96 96),Z1735,Z1735⟩,⟨Z2612,Z6428,Z2612,Z2612⟩,⟨Z3593,Z7358,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3609,Z7368,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R (R Z5637 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2632,Z6446,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3823,Z7589,Z270⟩,⟨Z1105,(R Z5223 u100 100),Z1105,Z1105⟩,⟨(R u104 Z1963 104),(R Z5778 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2812 126),Z6628,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z472,Z4633,Z7779,Z472⟩,⟨(R u121 Z1279 121),Z5382,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,Z6000,Z2232,Z2232⟩,⟨(R u57 Z3030 57),Z6852,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z653,Z5027,Z653,Z653⟩,⟨Z1497,(R Z5519 u96 96),Z1497,Z1497⟩,⟨Z2407,Z6240,Z2407,Z2407⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,Z7449,(R u65 Z31 65)⟩,⟨(R Z912 u84 84),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1805,(R (R Z5662 u100 100) u127 127),Z1805,Z1805⟩,⟨Z2659,Z6494,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),(R Z3922 u96 96),Z7639,(R u7 Z314 7)⟩,⟨Z1127,Z5261,Z1127,Z1127⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5817,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z2849,Z6670,Z2849,Z2849⟩⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R (R Z4915 u20 20) u84 84),Z7829,(R u76 (R u75 Z525 75) 76)⟩,⟨Z1340,(R Z5417 u127 127),Z1340,Z1340⟩,⟨(R Z2264 u12 12),Z6044,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3117,Z6889,Z3117,Z3117⟩⟩,⟨⟨Z695,(R Z5056 u127 127),Z695,Z695⟩,⟨Z1563,Z5570,Z1563,Z1563⟩,⟨(R (R Z2453 u103 103) u127 127),Z6300,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3447,Z7072,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,Z7508,(R u65 Z63 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5163 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1839 u40 40),(R (R Z5692 u100 100) u127 127),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2690 u20 20),Z6536,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4200,Z7698,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5309 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),(R Z5849 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2911,Z6723,Z2911,Z2911⟩⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z4953 u96 96),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨(R u75 Z1386 75),(R Z5436 u96 96),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6080,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3208 126),Z6924,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1612,(R (R Z5595 u96 96) u100 100),Z1612,Z1612⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,Z7135,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3763,Z7540,(R (R Z165 u12 12) u20 20)⟩,⟨Z1064,(R (R Z5184 u20 20) u84 84),Z1064,Z1064⟩,⟨Z1922,(R Z5737 u127 127),Z1922,Z1922⟩,⟨Z2748,Z6588,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z421 65),Z4407,Z7747,(R u65 Z421 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5348 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2185,Z5956,Z2185,Z2185⟩,⟨(R u121 Z2956 121),Z6808,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z620,(R Z4985 u96 96),Z620,Z620⟩,⟨Z1461,(R Z5498 u127 127),Z1461,Z1461⟩,⟨Z2346,Z6132,Z2346,Z2346⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6961,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5098 u20 20) u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1700 65),(R Z5617 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2589,Z6398,Z2589,Z2589⟩,⟨Z3564,Z7304,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z7401,(R u1 Z14 1)⟩,⟨Z882,(R (R (R Z5124 u20 20) u84 84) u96 96),Z882,Z882⟩,⟨(R Z1760 u100 100),(R (R Z5642 u96 96) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2643,Z6456,Z2643,Z2643⟩⟩,⟨⟨Z293,Z3833,Z7594,Z293⟩,⟨Z1109,(R Z5236 u96 96),Z1109,Z1109⟩,⟨Z1975,Z5790,Z1975,Z1975⟩,⟨(R u126 Z2818 126),Z6642,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4659,Z7791,(R u76 Z478 76)⟩,⟨Z1302,Z5390,Z1302,Z1302⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z6856,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5034,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5525 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2423,Z6260,Z2423,Z2423⟩,⟨Z3384,Z7012,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z7453,Z35⟩,⟨(R Z916 u84 84),(R (R (R Z5147 u20 20) u84 84) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z5670 u100 100),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨Z2663,Z6504,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),(R Z4069 u96 96),Z7656,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5275,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨Z2855,Z6696,Z2855,Z2855⟩⟩,⟨⟨(R u75 Z535 75),(R Z4924 u96 96),Z7851,(R u75 Z535 75)⟩,⟨(R Z1364 u11 11),Z5422,(R Z1364 u11 11),(R Z1364 u11 11)⟩,⟨Z2271,Z6054,Z2271,Z2271⟩,⟨Z3121,Z6893,Z3121,Z3121⟩⟩,⟨⟨Z702,(R (R (R Z5061 u20 20) u84 84) u100 100),Z702,Z702⟩,⟨Z1574,Z5578,Z1574,Z1574⟩,⟨(R u64 Z2473 64),Z6310,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3727,Z7518,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z5168 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1885,(R Z5698 u100 100),Z1885,Z1885⟩,⟨Z2703,Z6548,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z363 71),(R Z4263 u96 96),Z7708,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5317,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,(R Z5859 u127 127),Z2145,Z2145⟩,⟨(R u104 Z2923 104),Z6738,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4966 u96 96),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1395,(R Z5440 u96 96),Z1395,Z1395⟩,⟨Z2323,Z6094,Z2323,Z2323⟩,⟨(R u64 Z3220 64),Z6932,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5082 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1623,(R Z5601 u96 96),Z1623,Z1623⟩,⟨(R u121 Z2544 121),Z6360,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,Z7143,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3780,Z7549,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1073,(R (R Z5188 u20 20) u84 84),Z1073,Z1073⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5748,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2761,Z6600,Z2761,Z2761⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4428 u96 96),Z7753,(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5353 u100 100),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R u121 Z2960 121),Z6832,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z629,(R (R Z4990 u96 96) u127 127),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5507 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6142,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,Z6978,Z3322,Z3322⟩⟩,⟨⟨(R Z808 u96 96),(R (R (R Z5103 u20 20) u84 84) u100 100),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1706,(R Z5623 u96 96),Z1706,Z1706⟩,⟨Z2599,Z6410,Z2599,Z2599⟩,⟨Z3570,Z7328,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7424,(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z5128 u20 20) u84 84) u100 100),Z895,Z895⟩,⟨(R Z1764 u100 100),(R (R Z5646 u96 96) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2648,Z6466,Z2648,Z2648⟩⟩,⟨⟨Z297,Z3854,Z7598,Z297⟩,⟨Z1116,(R Z5243 u96 96),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2827,Z6650,Z2827,Z2827⟩⟩,⟨⟨(R u76 Z482 76),(R Z4732 u127 127),Z7796,(R u76 Z482 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5400,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2245,Z6022,Z2245,Z2245⟩,⟨(R u121 Z3058 121),Z6867,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z680,Z5043,Z680,Z680⟩,⟨(R u126 Z1546 126),(R (R Z5531 u100 100) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2428,Z6272,Z2428,Z2428⟩,⟨Z3390,Z7053,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7464,(R u1 Z39 1)⟩,⟨Z943,(R (R Z5151 u20 20) u84 84),Z943,Z943⟩,⟨Z1822,(R Z5676 u100 100),Z1822,Z1822⟩,⟨Z2668,Z6518,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4132 u20 20) u84 84),Z7682,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),Z5287,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R Z5834 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2874 u103 103),Z6704,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4933,(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1372,Z5426,Z1372,Z1372⟩,⟨(R u76 Z2278 76),Z6062,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6898,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5067 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1591,(R Z5585 u127 127),Z1591,Z1591⟩,⟨(R u104 Z2491 104),Z6324,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3471,Z7092,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3738,Z7525,(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5176 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1895,(R (R Z5704 u100 100) u127 127),Z1895,Z1895⟩,⟨(R (R Z2717 u84 84) u100 100),Z6562,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4320 u96 96),Z7733,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1182,(R Z5327 u96 96),Z1182,Z1182⟩,⟨(R (R Z2161 u46 46) u58 58),Z5866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6770,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z590 76),Z4975,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5457,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6939,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z758,(R (R (R Z5087 u20 20) u84 84) u127 127),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5607 u96 96) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z6370,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3530,Z7168,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3792,Z7554,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1077,Z1077⟩,⟨(R u104 Z1952 104),Z5757,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2769,Z6608,Z2769,Z2769⟩⟩,⟨⟨Z458,(R Z4459 u96 96),Z7764,Z458⟩,⟨(R u57 Z1248 57),Z5363,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2215 u11 11),Z5982,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R u121 Z2964 121),Z6840,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z641,(R Z4995 u100 100),Z641,Z641⟩,⟨Z1478,(R Z5511 u96 96),Z1478,Z1478⟩,⟨(R u126 Z2390 126),Z6158,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5111 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,(R Z5629 u96 96),Z1726,Z1726⟩,⟨Z2608,Z6420,Z2608,Z2608⟩,⟨Z3579,Z7353,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z7444,(R u65 Z23 65)⟩,⟨Z908,(R (R (R Z5133 u20 20) u84 84) u100 100),Z908,Z908⟩,⟨Z1788,(R Z5650 u96 96),Z1788,Z1788⟩,⟨Z2655,Z6484,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),Z3875,Z7627,(R u7 Z306 7)⟩,⟨Z1123,(R Z5247 u100 100),Z1123,Z1123⟩,⟨(R u104 Z2071 104),(R Z5810 u127 127),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2833,Z6662,Z2833,Z2833⟩⟩,⟨⟨Z491,(R (R (R Z4908 u20 20) u84 84) u96 96),Z7813,Z491⟩,⟨Z1336,(R Z5411 u127 127),Z1336,Z1336⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z3071,Z6885,Z3071,Z3071⟩⟩,⟨⟨Z686,(R Z5050 u127 127),Z686,Z686⟩,⟨Z1555,(R Z5558 u127 127),Z1555,Z1555⟩,⟨(R (R Z2448 u103 103) u127 127),Z6288,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3441,Z7060,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7485,(R u1 Z43 1)⟩,⟨Z961,(R (R Z5157 u20 20) u84 84),Z961,Z961⟩,⟨Z1832,(R Z5685 u100 100),Z1832,Z1832⟩,⟨Z2677,Z6526,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7693,(R u7 Z335 7)⟩,⟨(R u7 Z1149 7),Z5301,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2121 121),Z5841,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z4942,(R u76 (R u75 Z578 75) 76),(R u76 (R u75 Z578 75) 76)⟩,⟨(R u75 Z1379 75),(R (R Z5431 u96 96) u100 100),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u76 Z2287 76),Z6072,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3204 126),Z6918,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5071 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5589 u96 96) u100 100),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2507,Z6342,Z2507,Z2507⟩,⟨Z3491,Z7124,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3752,Z7530,Z141⟩,⟨Z1054,(R (R Z5180 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1905,(R Z5716 u127 127),Z1905,Z1905⟩,⟨(R (R Z2740 u54 54) u61 61),Z6572,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R Z4369 u96 96),Z7740,Z387⟩,⟨Z1206,(R Z5342 u96 96),Z1206,Z1206⟩,⟨Z2173,(R Z5870 u127 127),Z2173,Z2173⟩,⟨(R u121 Z2952 121),Z6795,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z603,(R Z4980 u96 96),Z603,Z603⟩,⟨(R u76 Z1430 76),(R Z5480 u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,Z6114,Z2339,Z2339⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6951,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5093 u20 20) u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R Z5613 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6386,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3547,Z7299,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z247,Z3806,Z7568,Z247⟩,⟨(R (R Z1098 u30 30) u54 54),Z5208,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z5770,Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z6620,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z466 u12 12),(R Z4473 u100 100),Z7772,(R Z466 u12 12)⟩,⟨(R u121 Z1271 121),Z5376,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2224 75),Z5990,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6846,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z649,Z5010,Z649,Z649⟩,⟨Z1487,(R Z5515 u96 96),Z1487,Z1487⟩,⟨Z2396,Z6166,Z2396,Z2396⟩,⟨Z3357,Z6997,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5115 u20 20) u84 84) u96 96) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5633 u96 96),Z1743,Z1743⟩,⟨Z2613,Z6436,Z2613,Z2613⟩,⟨Z3594,Z7359,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,Z7379,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R Z5639 u96 96),Z1757,Z1757⟩,⟨Z2634,Z6448,Z2634,Z2634⟩⟩,⟨⟨Z271,Z3824,Z7590,Z271⟩,⟨Z1106,Z5227,Z1106,Z1106⟩,⟨(R u104 Z1965 104),(R Z5785 u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2813 126),Z6632,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,Z4636,Z7780,Z473⟩,⟨(R u121 Z1280 121),Z5383,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u75 Z2233 75),Z6002,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u57 Z3031 57),Z6853,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,(R Z5028 u127 127),Z654,Z654⟩,⟨Z1498,(R (R Z5520 u96 96) u127 127),Z1498,Z1498⟩,⟨Z2413,Z6244,Z2413,Z2413⟩,⟨Z3376,Z7005,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,Z7450,(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z5138 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5663 u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2660,Z6496,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4052 u20 20) u84 84),Z7641,(R u7 Z315 7)⟩,⟨Z1128,Z5262,Z1128,Z1128⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5821,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z2850,Z6672,Z2850,Z2850⟩⟩,⟨⟨(R u76 (R u75 Z526 75) 76),(R (R Z4919 u20 20) u84 84),Z7837,(R u76 (R u75 Z526 75) 76)⟩,⟨Z1341,(R Z5418 u96 96),Z1341,Z1341⟩,⟨(R Z2266 u12 12),Z6046,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3118 u128 128),Z6890,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z699,(R (R Z5057 u20 20) u84 84),Z699,Z699⟩,⟨Z1565,(R Z5571 u127 127),Z1565,Z1565⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3451,Z7073,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3718,Z7510,(R u65 Z64 65)⟩,⟨(R Z969 u67 67),(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z5694 u100 100),Z1871,Z1871⟩,⟨Z2693,Z6538,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),Z4248,Z7701,(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5311 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,(R Z5851 u127 127),Z2131,Z2131⟩,⟨(R u104 Z2914 104),Z6727,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u76 Z583 76),Z4957,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u75 Z1387 75),(R Z5437 u96 96),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6086,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3209 126),Z6925,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5078 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5596 u96 96) u100 100),Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z6354,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3505,Z7137,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3775,Z7542,(R (R Z166 u12 12) u20 20)⟩,⟨Z1067,(R (R Z5185 u20 20) u84 84),Z1067,Z1067⟩,⟨(R Z1923 u103 103),Z5739,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2755,Z6592,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z422 65),Z4408,Z7750,(R u65 Z422 65)⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5349 u96 96),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2186,Z5958,Z2186,Z2186⟩,⟨(R u121 Z2957 121),Z6825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z621,(R Z4987 u96 96),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2347,Z6134,Z2347,Z2347⟩,⟨Z3318,Z6965,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5100 u20 20) u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1701 65),(R Z5618 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,Z6400,Z2590,Z2590⟩,⟨Z3566,Z7310,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7407,(R u1 Z15 1)⟩,⟨Z884,(R (R (R Z5125 u20 20) u84 84) u96 96),Z884,Z884⟩,⟨(R Z1761 u100 100),(R Z5643 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2645,Z6460,Z2645,Z2645⟩⟩,⟨⟨Z294,Z3835,Z7595,Z294⟩,⟨Z1110,(R Z5237 u96 96),Z1110,Z1110⟩,⟨(R u7 Z1990 7),Z5794,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2821,Z6644,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z479 76),Z4668,Z7792,(R u76 Z479 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5395,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2242,Z6016,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z6859,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5035 u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z5527 u100 100),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2425,Z6262,Z2425,Z2425⟩,⟨Z3385,Z7013,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,Z7454,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R (R Z5148 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5671 u100 100) u127 127),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2664,Z6506,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),(R Z4072 u96 96),Z7658,(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5276 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z5829,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z6698,Z2858,Z2858⟩⟩,⟨⟨(R u75 Z538 75),(R Z4925 u100 100),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R Z1365 u11 11),Z5423,(R Z1365 u11 11),(R Z1365 u11 11)⟩,⟨(R u76 Z2272 76),Z6056,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3123 u128 128),Z6894,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z703,(R (R Z5063 u20 20) u84 84),Z703,Z703⟩,⟨Z1577,(R Z5580 u127 127),Z1577,Z1577⟩,⟨(R u104 Z2482 104),Z6316,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3458,Z7086,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,Z7520,(R u65 Z68 65)⟩,⟨Z1044,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1044,Z1044⟩,⟨Z1888,(R Z5699 u100 100),Z1888,Z1888⟩,⟨(R Z2713 u100 100),Z6554,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4264 u96 96),Z7714,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1174 71),Z5319,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,(R Z5861 u127 127),Z2151,Z2151⟩,⟨(R Z2926 u128 128),Z6744,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4967 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1398,(R Z5441 u96 96),Z1398,Z1398⟩,⟨Z2325,Z6096,Z2325,Z2325⟩,⟨(R u64 Z3221 64),Z6936,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5083 u20 20) u84 84),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u64 Z1625 64),(R Z5602 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2547 121),Z6362,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,Z7145,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3782,Z7550,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1074,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1074,Z1074⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5749 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2764,Z6602,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z430 65),(R Z4432 u96 96),Z7755,(R u65 Z430 65)⟩,⟨Z1235,(R Z5354 u100 100),Z1235,Z1235⟩,⟨Z2194,Z5972,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z6835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z631,(R Z4992 u100 100),Z631,Z631⟩,⟨Z1474,(R Z5508 u127 127),Z1474,Z1474⟩,⟨(R u126 Z2384 126),Z6144,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z6980,Z3323,Z3323⟩⟩,⟨⟨Z811,(R (R Z5107 u20 20) u84 84),Z811,Z811⟩,⟨Z1712,(R (R Z5624 u96 96) u127 127),Z1712,Z1712⟩,⟨Z2602,Z6412,Z2602,Z2602⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7430,(R u65 Z20 65)⟩,⟨Z897,(R (R (R Z5129 u20 20) u84 84) u100 100),Z897,Z897⟩,⟨Z1765,(R Z5647 u96 96),Z1765,Z1765⟩,⟨Z2649,Z6468,Z2649,Z2649⟩⟩,⟨⟨Z298,Z3861,Z7601,Z298⟩,⟨Z1118,(R Z5244 u96 96),Z1118,Z1118⟩,⟨(R u7 Z1996 7),Z5800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6652,Z2828,Z2828⟩⟩,⟨⟨Z483,(R (R Z4904 u20 20) u84 84),Z7799,Z483⟩,⟨Z1316,Z5401,Z1316,Z1316⟩,⟨Z2247,Z6024,Z2247,Z2247⟩,⟨(R u121 Z3059 121),Z6870,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z681,Z5044,Z681,Z681⟩,⟨(R Z1547 u96 96),(R Z5541 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2431,Z6280,Z2431,Z2431⟩,⟨Z3412,Z7054,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,Z7470,(R u1 Z40 1)⟩,⟨Z954,(R (R Z5152 u20 20) u84 84),Z954,Z954⟩,⟨Z1826,(R Z5678 u100 100),Z1826,Z1826⟩,⟨Z2669,Z6520,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4136 u20 20) u84 84),Z7683,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z5296,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R Z5836 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6708,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z4934,(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨(R u75 Z1373 75),Z5427,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2280,Z6066,Z2280,Z2280⟩,⟨(R u126 Z3197 126),Z6899,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5068 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1600 u96 96),(R Z5586 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u104 Z2495 104),Z6328,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3472,Z7097,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,Z7527,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R (R (R Z5177 u20 20) u84 84) u127 127),Z1050,Z1050⟩,⟨Z1897,(R (R Z5706 u100 100) u127 127),Z1897,Z1897⟩,⟨(R (R Z2718 u84 84) u100 100),Z6564,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z368 71),Z4332,Z7734,(R u71 Z368 71)⟩,⟨Z1197,Z5333,Z1197,Z1197⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5867 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),Z6775,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4976,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1419 u12 12) u20 20),(R Z5463 u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2332,Z6108,Z2332,Z2332⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6942,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z761,(R (R Z5088 u20 20) u84 84),Z761,Z761⟩,⟨(R u1 Z1666 1),(R Z5608 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,Z6374,Z2556,Z2556⟩,⟨Z3534,Z7293,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3800,Z7561,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R Z5195 u96 96),Z1079,Z1079⟩,⟨(R u104 Z1953 104),Z5758,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2770,Z6614,Z2770,Z2770⟩⟩,⟨⟨Z459,(R Z4464 u96 96),Z7766,Z459⟩,⟨(R u121 Z1265 121),(R Z5372 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z5984,Z2217,Z2217⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6841,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,(R Z4998 u100 100),Z644,Z644⟩,⟨Z1479,(R Z5512 u96 96),Z1479,Z1479⟩,⟨(R u126 Z2391 126),Z6160,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5112 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5630 u96 96),Z1729,Z1729⟩,⟨Z2610,Z6422,Z2610,Z2610⟩,⟨Z3585,Z7354,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,Z7445,(R u65 Z28 65)⟩,⟨Z909,(R (R (R Z5134 u20 20) u84 84) u100 100),Z909,Z909⟩,⟨Z1789,(R (R Z5651 u96 96) u127 127),Z1789,Z1789⟩,⟨Z2656,Z6486,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z3881,Z7628,(R u7 Z308 7)⟩,⟨Z1124,(R Z5252 u100 100),Z1124,Z1124⟩,⟨(R u104 Z2072 104),Z5812,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2836,Z6664,Z2836,Z2836⟩⟩,⟨⟨(R u76 (R u75 Z520 75) 76),(R (R (R Z4909 u20 20) u84 84) u100 100),Z7819,(R u76 (R u75 Z520 75) 76)⟩,⟨Z1337,Z5413,Z1337,Z1337⟩,⟨Z2254,Z6038,Z2254,Z2254⟩,⟨(R u64 Z3088 64),Z6886,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z689,Z5052,Z689,Z689⟩,⟨Z1556,Z5561,Z1556,Z1556⟩,⟨(R Z2449 u103 103),Z6292,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3443,Z7061,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7491,(R u1 Z44 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5158 u20 20) u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1833,(R (R Z5686 u100 100) u127 127),Z1833,Z1833⟩,⟨Z2678,Z6528,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4184 u20 20) u84 84),Z7695,(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R Z5302 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),(R Z5842 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2885,Z6715,Z2885,Z2885⟩⟩,⟨⟨(R u76 (R u75 Z579 75) 76),Z4945,(R u76 (R u75 Z579 75) 76),(R u76 (R u75 Z579 75) 76)⟩,⟨(R u75 Z1381 75),(R Z5433 u96 96),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R Z2289 u100 100),Z6074,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3205 126),Z6919,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5590 u96 96) u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6344,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7129,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3754,Z7531,(R (R Z162 u12 12) u20 20)⟩,⟨Z1056,(R (R Z5181 u20 20) u84 84),Z1056,Z1056⟩,⟨(R Z1919 u103 103),Z5732,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6576,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4372 u96 96),Z7741,(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z5344 u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2177,(R Z5871 u127 127),Z2177,Z2177⟩,⟨(R u121 Z2953 121),Z6803,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z606,(R Z4981 u96 96),Z606,Z606⟩,⟨(R u76 Z1436 76),Z5486,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2342,Z6126,Z2342,Z2342⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6955,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z782,(R (R Z5095 u20 20) u84 84),Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z5614 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6390,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3548,Z7300,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z267,Z3808,Z7578,Z267⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5209 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R u126 Z2806 126),Z6622,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4575,Z7774,(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),Z5378,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2226,Z5992,Z2226,Z2226⟩,⟨Z3018,Z6847,Z3018,Z3018⟩⟩,⟨⟨Z650,(R Z5011 u127 127),Z650,Z650⟩,⟨Z1490,(R Z5516 u96 96),Z1490,Z1490⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3359,Z6999,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5634 u96 96),Z1744,Z1744⟩,⟨Z2619,Z6440,Z2619,Z2619⟩,⟨Z3595,Z7360,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41084 ok41084)
