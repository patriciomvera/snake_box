import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s20615 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 981883683269722164) (lf 155659) (lf 155659)) (node (lf 12684992669) (lf 9150666047623862812768) (lf 12684992669) (lf 12684992669)) (node (lf 69826438291503) (lf 828750296124784672) (lf 69826438291503) (lf 69826438291503)) (lf 837768490630152203)) (node (node (lf 120957017759898) (lf 8855446061760190873654) (lf 120957017759898) (lf 120957017759898)) (node (lf 1695947) (lf 1130494776672829472) (lf 1695947) (lf 1695947)) (node (lf 1693419988264353848) (lf 7969903258232626429990) (lf 1693419988264353848) (lf 1693419988264353848)) (lf 7822194192156302082076)) (node (node (lf 90068884478223274941366282) (lf 1008922871206674496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691792317210438565960) (lf 111055640625164) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3162395) (lf 8412724189696705167388)) (node (node (lf 3959873587) (lf 136347898544200) (lf 3959873587) (lf 3959873587)) (node (lf 6913040483) (lf 828753594659684372) (lf 6913040483) (lf 6913040483)) (lf 3490133) (lf 8412724198492798189612))) (node (node (node (lf 385041) (lf 837769590544482358) (lf 385041) (lf 385041)) (node (lf 4362592289) (lf 16441851916) (lf 4362592289) (lf 4362592289)) (node (lf 16175194289) (lf 91264028819492) (lf 16175194289) (lf 16175194289)) (lf 954865381221548043)) (node (node (lf 12819112095) (lf 1026922976333267002) (lf 12819112095) (lf 12819112095)) (node (lf 1728595) (lf 16442228772) (lf 1728595) (lf 1728595)) (node (lf 1126034063100707004) (lf 7969849220534656024624) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 7896026204447548293148)) (node (node (lf 1351106279510458404) (lf 1026940568519524416) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1558297154224275482) (lf 828750296124751884) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522857) (lf 7822230229749414133804)) (node (node (lf 34638441930791) (lf 8265105231896812109908) (lf 34638441930791) (lf 34638441930791)) (node (lf 13208400242012121219110) (lf 101158828146710) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342687) (lf 8264961099116549947444))) (node (node (node (lf 1243039680132456466) (lf 981884780365217846) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 14362984647) (lf 138003608223756) (lf 14362984647) (lf 14362984647)) (node (lf 2023651) (lf 1071957873766367268) (lf 2023651) (lf 2023651)) (lf 136347495432203)) (node (node (lf 15100813469) (lf 8486511182484352008250) (lf 15100813469) (lf 15100813469)) (node (lf 1531272257522401300) (lf 1103483075587145776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162371) (lf 8191327247407931654200) (lf 3162371) (lf 3162371)) (lf 918820090991345692)) (node (node (lf 7449485359) (lf 125352782102592) (lf 7449485359) (lf 7449485359)) (node (lf 14832804045) (lf 909820588183601164) (lf 14832804045) (lf 14832804045)) (lf 3522869) (lf 9150422824656682041388)) (node (node (lf 35737953558581) (lf 1035944470984310868) (lf 35737953558581) (lf 35737953558581)) (node (lf 16644964582) (lf 1071953475719790614) (lf 16644964582) (lf 16644964582)) (lf 3506539) (lf 1026919677798383668))) (node (node (node (lf 85232590957989897410068490) (lf 8265096208204882935862) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1053962173398221003) (lf 138003608223766) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8121147495) (lf 7453277330577507614758) (lf 8121147495) (lf 8121147495)) (lf 119855223881739)) (node (node (lf 12215238823) (lf 125351037042752) (lf 12215238823) (lf 12215238823)) (node (lf 999917878962176198) (lf 1130534361105285182) (lf 999917878962176198) (lf 999917878962176198)) (lf 3293453) (lf 8265096193911231774748)) (node (node (lf 16040583343) (lf 1117009263874179144) (lf 16040583343) (lf 16040583343)) (node (lf 1008928926708973774) (lf 118753161560084) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211591) (lf 8412634126500250615852)) (node (node (lf 34638576050203) (lf 9150593986731289870426) (lf 34638576050203) (lf 34638576050203)) (node (lf 15906726061) (lf 909811792090529818) (lf 15906726061) (lf 15906726061)) (lf 3219847) (lf 918833288486420532)))) (node (node (node (node (lf 188423) (lf 8855446060660679245876) (lf 188423) (lf 188423)) (node (lf 69823350956091) (lf 9150639028225121796196) (lf 69823350956091) (lf 69823350956091)) (node (lf 132507192058031) (lf 7010510433512864399392) (lf 132507192058031) (lf 132507192058031)) (lf 1080962874132037643)) (node (node (lf 120958896832669) (lf 1035927978309894198) (lf 120958896832669) (lf 120958896832669)) (node (lf 13893198023) (lf 1103483074513403936) (lf 13893198023) (lf 13893198023)) (node (lf 2056427) (lf 7453277332776530870314) (lf 2056427) (lf 2056427)) (lf 8633850931400998748188)) (node (node (lf 129205167055019) (lf 1080980466318344256) (lf 129205167055019) (lf 129205167055019)) (node (lf 136903762043093) (lf 111055640641548) (lf 136903762043093) (lf 136903762043093)) (lf 3375389) (lf 1008892086894460956)) (node (node (lf 1482805) (lf 963882478899740748) (lf 1482805) (lf 1482805)) (node (lf 15772459235) (lf 972868784883023892) (lf 15772459235) (lf 15772459235)) (lf 3424599) (lf 9150611975841031946284))) (node (node (node (lf 1695919) (lf 8043618185729653817398) (lf 1695919) (lf 1695919)) (node (lf 46734412161093) (lf 134700912082956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974449) (lf 1071947978161569828) (lf 1974449) (lf 1974449)) (lf 102263037575179)) (node (node (lf 14966841503) (lf 1116994970222854202) (lf 14966841503) (lf 14966841503)) (node (lf 5839151171) (lf 1130500274633703462) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 7969903263730184568880) (lf 69826438225983) (lf 69826438225983)) (lf 8633895967397272535068)) (node (node (lf 103915728511147) (lf 1117012562409111616) (lf 103915728511147) (lf 103915728511147)) (node (lf 122610245001371) (lf 909815090625380364) (lf 122610245001371) (lf 122610245001371)) (lf 3309867) (lf 8486313016404165951532)) (node (node (lf 93696104730989123407855654) (lf 963886876946251860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16040911047) (lf 828753594659684374) (lf 16040911047) (lf 16040911047)) (lf 3424613) (lf 9150404814656219037748))) (node (node (node (lf 10256777044238822162438) (lf 1053942375476887606) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 48933166964805) (lf 16441966612) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 108856349327396) (lf 2056403) (lf 2056403)) (lf 131948912115723)) (node (node (lf 2886000675) (lf 1026922978078392378) (lf 2886000675) (lf 2886000675)) (node (lf 134155184283858) (lf 1130525564072607792) (lf 134155184283858) (lf 134155184283858)) (node (lf 3227907) (lf 8781541996272953114686) (lf 3227907) (lf 3227907)) (lf 1008892084880932892)) (node (node (lf 4228243495) (lf 1080992560946430016) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 972874282441244684) (lf 53332690034775) (lf 53332690034775)) (lf 3522871) (lf 981879282807078956)) (node (node (lf 66524816023607) (lf 1117009264277127252) (lf 66524816023607) (lf 66524816023607)) (node (lf 1630363545429098538) (lf 891817184522125334) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3359091) (lf 1116991671687970868))) (node (node (node (lf 981886983952629915) (lf 8265105215404137693238) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 42336231399437) (lf 137999044345882) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 7305739406784581795878) (lf 8523800663) (lf 8523800663)) (lf 1053967664244621323)) (node (node (lf 126456052433063) (lf 8456306752) (lf 126456052433063) (lf 126456052433063)) (node (lf 1108007568553951430) (lf 1130534363252768862) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260687) (lf 9150539909450900865052)) (node (node (lf 4362477613) (lf 117656200593480) (lf 4362477613) (lf 4362477613)) (node (lf 1008928926440472734) (lf 891797393312530452) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3408201) (lf 8412670155297269645356)) (node (node (lf 1414164371814563866) (lf 9150621008329054142554) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15906676941) (lf 7453250302382673575962) (lf 15906676941) (lf 15906676941)) (lf 85766202163207) (lf 8634031088580233429044)))) (node (node (node (node (lf 221195) (lf 1026919679543509044) (lf 221195) (lf 221195)) (node (lf 860289795624386718) (lf 9150639029324633423974) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1080995317913796782) (lf 7453250305681208459296) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 954863182198259723)) (node (node (lf 4228128799) (lf 1080963974583681078) (lf 4228128799) (lf 4228128799)) (node (lf 16040714439) (lf 1130514567882424352) (lf 16040714439) (lf 16040714439)) (node (lf 2056413) (lf 8191264189316566958122) (lf 2056413) (lf 2056413)) (lf 7896017197248293535772)) (node (node (lf 128655344107691) (lf 1008923970718318656) (lf 128655344107691) (lf 128655344107691)) (node (lf 16711885015) (lf 765696601867108364) (lf 16711885015) (lf 16711885015)) (lf 3178785) (lf 9150620974244193681436)) (node (node (lf 1387137825643986964) (lf 8634103159368411021388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 195719848542244) (lf 909831583300042772) (lf 195719848542244) (lf 195719848542244)) (lf 3440987) (lf 1035922480751755308))) (node (node (node (lf 3288604689) (lf 8633913996089433210934) (lf 3288604689) (lf 3288604689)) (node (lf 11953940565911115702338) (lf 137999849668620) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 811059) (lf 891809487940616228) (lf 811059) (lf 811059)) (lf 116553870213131)) (node (node (lf 53330676293661) (lf 9150503897146556252218) (lf 53330676293661) (lf 53330676293661)) (node (lf 14698586323) (lf 1130534359494672422) (lf 14698586323) (lf 14698586323)) (node (lf 1040481) (lf 7305766438277950718008) (lf 1040481) (lf 1040481)) (lf 837755296893321244)) (node (node (lf 129754184655018) (lf 1053965465221333056) (lf 129754184655018) (lf 129754184655018)) (node (lf 9224362949183415074970) (lf 111055640756236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3506477) (lf 7822239236948668891180)) (node (node (lf 101717107957927) (lf 8412724220483030745172) (lf 101717107957927) (lf 101717107957927)) (node (lf 131407143297191) (lf 972868784883023894) (lf 131407143297191) (lf 131407143297191)) (lf 3359079) (lf 9150422829054728552500))) (node (node (node (lf 1777825) (lf 1008906378532159542) (lf 1777825) (lf 1777825)) (node (lf 1663051) (lf 138004682096660) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 972886377069330468) (lf 1728691) (lf 1728691)) (lf 1026932871938015243)) (node (node (lf 6778363941) (lf 1053944575842664506) (lf 6778363941) (lf 6778363941)) (node (lf 52232775721031) (lf 1103490772705525816) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7969903275824812474438) (lf 3318163) (lf 3318163)) (lf 1080949679992602652)) (node (node (lf 11879702695) (lf 131949851967552) (lf 11879702695) (lf 11879702695)) (node (lf 69825364451415) (lf 909831583300042764) (lf 69825364451415) (lf 69825364451415)) (lf 3473723) (lf 1053936877918748716)) (node (node (lf 8120639541) (lf 1008923972731666518) (lf 8120639541) (lf 8120639541)) (node (lf 131407411765419) (lf 972888576092618774) (lf 131407411765419) (lf 131407411765419)) (lf 3252619) (lf 963869282075738164))) (node (node (node (lf 18143888236557) (lf 963870384271835190) (lf 18143888236557) (lf 18143888236557)) (node (lf 182524098150412) (lf 1130504671874973722) (lf 182524098150412) (lf 182524098150412)) (node (lf 7986667575) (lf 8781478932684030279718) (lf 7986667575) (lf 7986667575)) (lf 1080992560946429963)) (node (node (lf 3825606693) (lf 1008918473160097856) (lf 3825606693) (lf 3825606693)) (node (lf 66526426882133) (lf 2416082956) (lf 66526426882133) (lf 66526426882133)) (lf 3227925) (lf 8412679153700431380508)) (node (node (lf 91882494649641645491191824) (lf 1053967664244621384) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510338081) (lf 855771894291628052) (lf 6510338081) (lf 6510338081)) (lf 3440973) (lf 954857687458938924)) (node (node (lf 9224227824150620029082) (lf 1080983765792981082) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1957999) (lf 7969822186842263846938) (lf 1957999) (lf 1957999)) (lf 810742494416699403) (lf 8265105214304626065460)))) (node (node (node (node (lf 9887652997286160605194) (lf 1053941277307781172) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 105015575691422) (lf 1080992561886003306) (lf 105015575691422) (lf 105015575691422)) (node (lf 1974385) (lf 7453340377673756033056) (lf 1974385) (lf 1974385)) (lf 100064014286859)) (node (node (lf 6375596059) (lf 954865381221597242) (lf 6375596059) (lf 6375596059)) (node (lf 15034073292) (lf 138000118136868) (lf 15034073292) (lf 15034073292)) (node (lf 2007229) (lf 7305739412282139934768) (lf 2007229) (lf 2007229)) (lf 810733703289798684)) (node (node (lf 26941055131661) (lf 1080981565829988416) (lf 26941055131661) (lf 26941055131661)) (node (lf 16711950553) (lf 84666958954508) (lf 16711950553) (lf 16711950553)) (lf 3260711) (lf 1080949680932519964)) (node (node (lf 134152768102578) (lf 1035940072937799756) (lf 134152768102578) (lf 134152768102578)) (node (lf 134156258156770) (lf 972862187813158934) (lf 134156258156770) (lf 134156258156770)) (lf 3162463) (lf 1116987274044571692))) (node (node (node (lf 5570224147) (lf 100060390490166) (lf 5570224147) (lf 5570224147)) (node (lf 56630687899719) (lf 138001460477964) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 101159633616932) (lf 2056437) (lf 2056437)) (lf 125351036977163)) (node (node (lf 10625756967207516225552) (lf 963872583295090746) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933972254741) (lf 1130512369530224682) (lf 48933972254741) (lf 48933972254741)) (node (lf 991297) (lf 7969885253729721565240) (lf 991297) (lf 991297)) (lf 8633913981795782049820)) (node (node (lf 1433647) (lf 1035953265466703936) (lf 1433647) (lf 1433647)) (node (lf 14832853149) (lf 91264028819468) (lf 14832853149) (lf 14832853149)) (lf 3391797) (lf 9150404810258172526636)) (node (node (lf 1107986675685277862) (lf 8486529211176512684116) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 16712081639) (lf 828759092217905174) (lf 16712081639) (lf 16712081639)) (lf 3359083) (lf 954862082686713908))) (node (node (node (lf 1269787) (lf 8412634131997808754742) (lf 1269787) (lf 1269787)) (node (lf 120410416455883) (lf 138000118136854) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007253) (lf 6789194543922755797030) (lf 2007253) (lf 2007253)) (lf 112158642372619)) (node (node (lf 6912663591) (lf 116553870278720) (lf 6912663591) (lf 6912663591)) (node (lf 103367511432038939215151174) (lf 1130534360702631992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 8781650096957661364312) (lf 3178765) (lf 3178765)) (lf 1116978477548503068)) (node (node (lf 12819226795) (lf 963886874261880904) (lf 12819226795) (lf 12819226795)) (node (lf 123710025195735) (lf 972886377069330444) (lf 123710025195735) (lf 123710025195735)) (lf 3350935) (lf 918828887084433452)) (node (node (lf 16711622839) (lf 9150639020528540401750) (lf 16711622839) (lf 16711622839)) (node (lf 9224435015574619766954) (lf 720660607338283034) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473785) (lf 1116991671688036404))) (node (node (node (lf 1279039888305635340) (lf 9150566945342316298294) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 7449731147) (lf 1130525562596212762) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 8191210143922015158310) (lf 16577781975) (lf 16577781975)) (lf 131949851967499)) (node (node (lf 1400875) (lf 1117004865827602496) (lf 1400875) (lf 1400875)) (node (lf 53332287332425) (lf 101158828015628) (lf 53332287332425) (lf 53332287332425)) (lf 3227927) (lf 963856090620674076)) (node (node (lf 16107577516) (lf 126452293746760) (lf 16107577516) (lf 16107577516)) (node (lf 15101304993) (lf 972865486348091412) (lf 15101304993) (lf 15101304993)) (lf 3375445) (lf 8855401020266358947884)) (node (node (lf 12685107373) (lf 1026943868799320160) (lf 12685107373) (lf 12685107373)) (node (lf 69826572574767) (lf 7453376403172240179226) (lf 69826572574767) (lf 69826572574767)) (lf 1026915279751708683) (lf 9150548929844295155764))))) (node (node (node (node (node (lf 548875) (lf 8412724202890844700724) (lf 548875) (lf 548875)) (node (lf 851282596235411612) (lf 1080987064327864416) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 132507192090855) (lf 87965493919776) (lf 132507192090855) (lf 132507192090855)) (lf 98960341893131)) (node (node (lf 990895282853224602) (lf 1008906380545622070) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1695943) (lf 1130496975696117792) (lf 1695943) (lf 1695943)) (node (lf 16712130745) (lf 8191264187117543702566) (lf 16712130745) (lf 16712130745)) (lf 7895981168451274506268)) (node (node (lf 90068884532267569981440010) (lf 1026937269984591936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12691900407449987498068) (lf 118753161543692) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3195163) (lf 8486511165991677591580)) (node (node (lf 12282405043) (lf 8486457149184428113996) (lf 12282405043) (lf 12282405043)) (node (lf 7181475939) (lf 855775192826560532) (lf 7181475939) (lf 7181475939)) (lf 3539285) (lf 9150593961442522431532))) (node (node (node (lf 81605370723245044590002182) (lf 837769591081353270) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477601) (lf 16844505100) (lf 4362477601) (lf 4362477601)) (node (lf 16175194289) (lf 891803990382395428) (lf 16175194289) (lf 16175194289)) (lf 963872580610506763)) (node (node (lf 14966595743) (lf 1035930175722225722) (lf 14966595743) (lf 14966595743)) (node (lf 5839167571) (lf 134704670638116) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 972874282441408560) (lf 8523735135) (lf 8523735135)) (lf 8264961085922410414108)) (node (node (lf 1351106279510458380) (lf 1035947767908483136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1558295504352788506) (lf 855771894291628044) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195179) (lf 7896017206044386557996)) (node (node (lf 34638441930775) (lf 8412679184486756958292) (lf 34638441930775) (lf 34638441930775)) (node (lf 13208400238163494748198) (lf 4563697686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3514795) (lf 8412535051706494795828))) (node (node (node (lf 47832446984211) (lf 1008906378532094006) (lf 47832446984211) (lf 47832446984211)) (node (lf 15436726471) (lf 138004682096652) (lf 15436726471) (lf 15436726471)) (node (lf 2023635) (lf 104458168549412) (lf 2023635) (lf 2023635)) (lf 8456241163)) (node (node (lf 123156108132508) (lf 9150593969139103825978) (lf 123156108132508) (lf 123156108132508)) (node (lf 1098999269854716114) (lf 1130507971886301232) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3187075) (lf 8781650079365475319864) (lf 3187075) (lf 3187075)) (lf 954848888547180572)) (node (node (lf 3154468903) (lf 1080990361923141696) (lf 3154468903) (lf 3154468903)) (node (lf 14832803997) (lf 972870983906312204) (lf 14832803997) (lf 14832803997)) (lf 3359031) (lf 94562832351276)) (node (node (lf 3825655861) (lf 9150639019429028773972) (lf 3825655861) (lf 3825655861)) (node (lf 16644964580) (lf 891813885987192854) (lf 16644964580) (lf 16644964580)) (lf 3539307) (lf 1035926877187342388))) (node (node (node (lf 120409073885339) (lf 8412670160794827784246) (lf 120409073885339) (lf 120409073885339)) (node (lf 128657491853515) (lf 138004682096662) (lf 128657491853515) (lf 128657491853515)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479)) (lf 1053965465221333003)) (node (node (lf 15436464295) (lf 126450682888256) (lf 15436464295) (lf 15436464295)) (node (lf 1108007568621101266) (lf 1130534361642156102) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162383) (lf 8412670146501176623132)) (node (node (lf 8781505959783715651750) (lf 116556688949320) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8265145767599913156766) (lf 828746997589819412) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227975) (lf 8486421102795223040044)) (node (node (lf 32439015923739) (lf 1008926171754922074) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175177957) (lf 972862187813240858) (lf 16175177957) (lf 16175177957)) (lf 3416479) (lf 7896161325630509187124)))) (node (node (node (node (lf 319495) (lf 9150593965840568942644) (lf 319495) (lf 319495)) (node (lf 69823350956087) (lf 1053967665586847844) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407411994831) (lf 747685503637438496) (lf 131407411994831) (lf 131407411994831)) (lf 98964502642699)) (node (node (lf 1302559) (lf 8855491097756464660534) (lf 1302559) (lf 1302559)) (node (lf 14966972619) (lf 1130507970812559392) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 7453313361573549899818) (lf 2056411) (lf 2056411)) (lf 9150359765465805717532)) (node (node (lf 102266259734699) (lf 1117009263874179136) (lf 102266259734699) (lf 102266259734699)) (node (lf 14564384981) (lf 118753161560076) (lf 14564384981) (lf 14564384981)) (lf 3440925) (lf 8486529180390187106332)) (node (node (lf 1387139475112869924) (lf 981896877409255500) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 15772475619) (lf 909820588183601172) (lf 15772475619) (lf 15772475619)) (lf 3211609) (lf 1026915281496997932))) (node (node (node (lf 13825851550) (lf 8264979114614571089974) (lf 13825851550) (lf 13825851550)) (node (lf 55530505183301) (lf 137999446966284) (lf 55530505183301) (lf 55530505183301)) (node (lf 974947) (lf 909820588183601188) (lf 974947) (lf 974947)) (lf 4832362507)) (node (node (lf 999903581619609754) (lf 102263037624378) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 6107586627) (lf 1130507971215212582) (lf 6107586627) (lf 6107586627)) (node (lf 14093884494345342271550) (lf 8191327243009885143088) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 8855256896282189807644)) (node (node (lf 130304007577771) (lf 119855223881792) (lf 130304007577771) (lf 130304007577771)) (node (lf 9224371956933029675210) (lf 972865486348091404) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375405) (lf 9150395803058917769260)) (node (node (lf 93696104703966975552176150) (lf 8265123246295321624660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16040911015) (lf 855775192826560534) (lf 16040911015) (lf 16040911015)) (lf 3457381) (lf 819754096684089396))) (node (node (node (lf 10256777044239291965446) (lf 1080963973643763766) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1477229061188665412) (lf 134702522892308) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2056371) (lf 111055641018404) (lf 2056371) (lf 2056371)) (lf 954875276826345483)) (node (node (lf 3557072931) (lf 9150620990736868098106) (lf 3557072931) (lf 3557072931)) (node (lf 134155184308437) (lf 1130534360165761072) (lf 134155184308437) (lf 134155184308437)) (node (lf 3252619) (lf 7969903271426765963326) (lf 3252619) (lf 3252619)) (lf 1026906483658850332)) (node (node (lf 7449468967) (lf 1117021358502264896) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701915) (lf 909828284765110284) (lf 69825498701915) (lf 69825498701915)) (lf 3359035) (lf 1008900880973955116)) (node (node (lf 8120639543) (lf 981902374967394390) (lf 8120639543) (lf 8120639543)) (node (lf 1630363545428901930) (lf 972881979022753814) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391859) (lf 98964502741044))) (node (node (node (lf 119859250954395) (lf 8412679167994082541622) (lf 119859250954395) (lf 119859250954395)) (node (lf 182524098199620) (lf 1130494776270176282) (lf 182524098199620) (lf 182524098199620)) (node (lf 8523800631) (lf 7453313359374526644262) (lf 8523800631) (lf 8523800631)) (lf 1080989262411497483)) (node (node (lf 3288653861) (lf 954875276826345536) (lf 3288653861) (lf 3288653861)) (node (lf 1777753) (lf 1476558860) (lf 1777753) (lf 1777753)) (lf 3293455) (lf 954848891365916700)) (node (node (lf 7583703085) (lf 119855223881800) (lf 7583703085) (lf 7583703085)) (node (lf 1004422578034032798) (lf 909811792090447892) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457353) (lf 8486457131592242069548)) (node (node (lf 1414162721943142426) (lf 1035947769519194202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15906676909) (lf 7453277323980437848090) (lf 15906676909) (lf 15906676909)) (lf 85766202163211) (lf 9150539922645040398388)))) (node (node (node (node (lf 352267) (lf 9150620987438333214772) (lf 352267) (lf 352267)) (node (lf 105015844192430) (lf 1053968765098475622) (lf 105015844192430) (lf 105015844192430)) (node (lf 1080995317913600174) (lf 7969759139746015428640) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1008906378532012043)) (node (node (lf 6375612447) (lf 1116992771602710582) (lf 6375612447) (lf 6375612447)) (node (lf 16040845519) (lf 1103500666699710496) (lf 16040845519) (lf 16040845519)) (node (lf 2056381) (lf 8191327239711350259754) (lf 2056381) (lf 2056381)) (lf 8264952078723155656732)) (node (node (lf 128655344124075) (lf 1026938369496236096) (lf 128655344124075) (lf 128655344124075)) (node (lf 136904298930389) (lf 792718200033984524) (lf 136904298930389) (lf 136904298930389)) (lf 3211553) (lf 1035913684658733084)) (node (node (lf 1387139475112755220) (lf 9150611993433217990732) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1603336999258325028) (lf 720660604922314774) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473755) (lf 9150638997438796218412))) (node (node (node (lf 1543675923) (lf 8855274924974350483510) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 138000118136844) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 909823886718533668) (lf 679987) (lf 679987)) (lf 117653516058635)) (node (node (lf 10625612834976808796176) (lf 8265096210403906191418) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14698602707) (lf 1130500274902138922) (lf 14698602707) (lf 14698602707)) (node (lf 1040449) (lf 7453340390867895566392) (lf 1040449) (lf 1040449)) (lf 7527109337371195686940)) (node (node (lf 1062952877965025450) (lf 1080987063388209216) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 15101305051) (lf 118753161674764) (lf 15101305051) (lf 15101305051)) (lf 3522861) (lf 7896026213243641315372)) (node (node (lf 855785096552530086) (lf 8486511196778003169364) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9076870067985174806694) (lf 999890383049900054) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231) (lf 837768495193604148))) (node (node (node (lf 14564139169) (lf 1116992771199664182) (lf 14564139169) (lf 14564139169)) (node (lf 58829979623499) (lf 137999044263958) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224480056518695862450) (lf 999910174259494948) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1053954470104891403)) (node (node (lf 6778429477) (lf 1080966173606936634) (lf 6778429477) (lf 6778429477)) (node (lf 52232775720983) (lf 1130514569493037112) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 8191264204709729747014) (lf 3514795) (lf 3514795)) (lf 1116978477548437532)) (node (node (lf 12819243183) (lf 136347898544192) (lf 12819243183) (lf 12819243183)) (node (lf 69825364451407) (lf 972881979022753804) (lf 69825364451407) (lf 69825364451407)) (lf 3506491) (lf 1080958476085624876)) (node (node (lf 8120705081) (lf 9150611998930776129622) (lf 8120705081) (lf 8120705081)) (node (lf 9224444023324234498250) (lf 999917870841004054) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3375481) (lf 981883680853655604))) (node (node (node (lf 15944730714125) (lf 8265123229802647207990) (lf 15944730714125) (lf 15944730714125)) (node (lf 129757137707210) (lf 1130507970409906202) (lf 129757137707210) (lf 129757137707210)) (node (lf 16712130791) (lf 855775193229410342) (lf 16712130791) (lf 16712130791)) (lf 1117021358502264843)) (node (node (lf 1333096279248781348) (lf 1026932871938015296) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 53332287348809) (lf 91262015406092) (lf 53332287348809) (lf 53332287348809)) (lf 3277077) (lf 8486466129995403804700)) (node (node (lf 132503030849709) (lf 1117018059967332424) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101321437) (lf 87965493886996) (lf 15101321437) (lf 15101321437)) (lf 3457357) (lf 8043744281021662281772)) (node (node (lf 9224218816401005428890) (lf 1117012562812010586) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 62129856929895) (lf 7305766421785276301338) (lf 62129856929895) (lf 62129856929895)) (lf 837764092583575559) (lf 8412679166894570913844)))) (node (node (node (node (lf 9887797112474236461066) (lf 9150666023434607001652) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35738356228145) (lf 1117021358905032810) (lf 35738356228145) (lf 35738356228145)) (node (lf 7584210993) (lf 7969849211738563002400) (lf 7584210993) (lf 7584210993)) (lf 102258876825607)) (node (node (lf 4228112407) (lf 963872580610555962) (lf 4228112407) (lf 4228112407)) (node (lf 16107815116) (lf 134701985955876) (lf 16107815116) (lf 16107815116)) (node (lf 1941725) (lf 7453313364872084783152) (lf 1941725) (lf 1941725)) (lf 6863008536317934354460)) (node (node (lf 24741897609229) (lf 1117010363385823296) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 891797393312530444) (lf 1794139) (lf 1794139)) (lf 3309863) (lf 1116978477951549468)) (node (node (lf 134153036538034) (lf 9150639015030982262860) (lf 134153036538034) (lf 134153036538034)) (node (lf 1892455) (lf 855771894291628054) (lf 1892455) (lf 1892455)) (lf 3211615) (lf 819754092523339828))) (node (node (node (lf 46732801187861) (lf 918834384642506806) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630151012419) (lf 16442228748) (lf 56630151012419) (lf 56630151012419)) (node (lf 2007251) (lf 891813885987192868) (lf 2007251) (lf 2007251)) (lf 126450682822667)) (node (node (lf 10625756967207516209168) (lf 8265123232001670463546) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1531272257522516036) (lf 1130514568553513002) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 925793) (lf 8191246182614638837816) (lf 925793) (lf 925793)) (lf 9150422815860589019164)) (node (node (lf 3288719403) (lf 1053967664244621376) (lf 3288719403) (lf 3288719403)) (node (lf 15101305045) (lf 909818389160312844) (lf 15101305045) (lf 15101305045)) (lf 3424565) (lf 837764092986343468)) (node (node (lf 1107989974287311014) (lf 9150611997831264501844) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16712081637) (lf 855780690384781334) (lf 16712081637) (lf 16712081637)) (lf 3391851) (lf 963869282075672628))) (node (node (node (lf 50031738724379) (lf 9150503894947532996662) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314784459) (lf 138000520839190) (lf 129207314784459) (lf 129207314784459)) (node (lf 2007221) (lf 7010555472807673069606) (lf 2007221) (lf 2007221)) (lf 1053958868151468043)) (node (node (lf 30239724199971) (lf 117653516124224) (lf 30239724199971) (lf 30239724199971)) (node (lf 122610110881991) (lf 1130512370872401982) (lf 122610110881991) (lf 122610110881991)) (lf 3195149) (lf 9150503880653881835548)) (node (node (lf 16040452267) (lf 1008922871206674504) (lf 16040452267) (lf 16040452267)) (node (lf 123710025162959) (lf 999910174259494924) (lf 123710025162959) (lf 123710025162959)) (lf 3547567) (lf 1026915279751938092)) (node (node (lf 16711622837) (lf 1080981566769725526) (lf 16711622837) (lf 16711622837)) (node (lf 16175177963) (lf 7305631313796454940698) (lf 16175177963) (lf 16175177963)) (lf 3506553) (lf 98964502806580))) (node (node (node (lf 1279038238836817932) (lf 981884782781349942) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6375989319) (lf 1130534358689366042) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 972868784883269670) (lf 16577781943) (lf 16577781943)) (lf 136347898544139)) (node (node (lf 58827831877675) (lf 112158642372672) (lf 58827831877675) (lf 58827831877675)) (node (lf 66526963769429) (lf 104457765552140) (lf 66526963769429) (lf 66526963769429)) (lf 3277079) (lf 8265123215508996046876)) (node (node (lf 1466419) (lf 1117021358502264904) (lf 1466419) (lf 1466419)) (node (lf 15101272225) (lf 101158828146708) (lf 15101272225) (lf 15101272225)) (lf 3391829) (lf 963864886713696300)) (node (node (lf 12685107357) (lf 8855473106447699329120) (lf 12685107357) (lf 12685107357)) (node (lf 69826438324327) (lf 8191264180520473935898) (lf 69826438324327) (lf 69826438324327)) (lf 1053936877918584843) (lf 8265123228703135580212))))) (node (node (node (node (node (lf 286739) (lf 8486511179185817124916) (lf 286739) (lf 286739)) (node (lf 1564735) (lf 1117015861346893920) (lf 1564735) (lf 1564735)) (node (lf 132507192090831) (lf 972865486348124192) (lf 132507192090831) (lf 132507192090831)) (lf 1026919677798285323)) (node (node (lf 990895282853224602) (lf 9150611981338590085174) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1827023) (lf 1103478676466827296) (lf 1827023) (lf 1827023)) (node (lf 16711884985) (lf 8781559997477323096102) (lf 16711884985) (lf 16711884985)) (lf 8043555121041219354652)) (node (node (lf 129204361732267) (lf 1035944469373550656) (lf 129204361732267) (lf 129204361732267)) (node (lf 12691900403601495457864) (lf 122052099080204) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3244315) (lf 8855446047466539712540)) (node (node (lf 12550840499) (lf 9150539935839179931724) (lf 12550840499) (lf 12550840499)) (node (lf 7181492323) (lf 91264028819476) (lf 7181492323) (lf 7181492323)) (lf 3359063) (lf 1008900882987483180))) (node (node (node (lf 1433759) (lf 7822257256844736544822) (lf 1433759) (lf 1433759)) (node (lf 4765294659) (lf 134700509380620) (lf 4765294659) (lf 4765294659)) (node (lf 1974509) (lf 909818389160312868) (lf 1974509) (lf 1974509)) (lf 1026922976333217803)) (node (node (lf 12819095707) (lf 1053944574500143162) (lf 12819095707) (lf 12819095707)) (node (lf 6107603027) (lf 138004682096676) (lf 6107603027) (lf 6107603027)) (node (lf 8523735103) (lf 7969885249331675054128) (lf 8523735103) (lf 8523735103)) (lf 8412535038512355262492)) (node (node (lf 1351104630041640972) (lf 1053962166686400576) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12765570287405265141786) (lf 87965493886988) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244331) (lf 8264952087519248678956)) (node (node (lf 31339772698647) (lf 8634040113371674230868) (lf 31339772698647) (lf 31339772698647)) (node (lf 13208400242012120989734) (lf 118753161674774) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375461) (lf 8486322028001467220020))) (node (node (node (lf 10256632915856606773254) (lf 1026920777310011446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15436792007) (lf 137999044263956) (lf 15436792007) (lf 15436792007)) (node (lf 2023603) (lf 909831583300042788) (lf 2023603) (lf 2023603)) (lf 112155286896651)) (node (node (lf 2617548835) (lf 1008908579568877626) (lf 2617548835) (lf 2617548835)) (node (lf 1098999269854716114) (lf 1130512369932877872) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3195139) (lf 7969885257028256448574) (lf 3195139) (lf 3195139)) (lf 963856087936139292)) (node (node (lf 4228243499) (lf 1117019159478976576) (lf 4228243499) (lf 4228243499)) (node (lf 14832738461) (lf 891809487940616204) (lf 14832738461) (lf 14832738461)) (lf 3408183) (lf 954857684640202796)) (node (node (lf 66524279136309) (lf 1053958869493825620) (lf 66524279136309) (lf 66524279136309)) (node (lf 61030076604459) (lf 972878680487821334) (lf 61030076604459) (lf 61030076604459)) (lf 3285391) (lf 1053941275965259828))) (node (node (node (lf 102265185861787) (lf 9150539923744552026166) (lf 102265185861787) (lf 102265185861787)) (node (lf 128657491869899) (lf 1103469879971020826) (lf 128657491869899) (lf 128657491869899)) (node (lf 8121147447) (lf 7010591501604692099110) (lf 8121147447) (lf 8121147447)) (lf 1080987063388209163)) (node (node (lf 15436529831) (lf 131948912115776) (lf 15436529831) (lf 15436529831)) (node (lf 1108004270019068102) (lf 1130525565817438282) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211535) (lf 8486457122796149047324)) (node (node (lf 1450033) (lf 1053959967663112264) (lf 1450033) (lf 1450033)) (node (lf 1008928926708973726) (lf 855768595756695572) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3260743) (lf 918828890439909420)) (node (node (lf 1414164371814629418) (lf 9150612001129799385178) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16175177933) (lf 6789149501329412243482) (lf 16175177933) (lf 16175177933)) (lf 3359103) (lf 8265096207105371308084)))) (node (node (node (node (lf 581639) (lf 1008905281033994292) (lf 581639) (lf 581639)) (node (lf 69823216705591) (lf 1080989263351119972) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407411994799) (lf 7453232291282698944544) (lf 131407411994799) (lf 131407411994799)) (lf 837769590141796359)) (node (node (lf 2214846491) (lf 9150639002936354357302) (lf 2214846491) (lf 2214846491)) (node (lf 16040714443) (lf 134700912377888) (lf 16040714443) (lf 16040714443)) (node (lf 2056379) (lf 7453340383171314171946) (lf 2056379) (lf 2056379)) (lf 810733699129049116)) (node (node (lf 128654538801323) (lf 116556688949312) (lf 128654538801323) (lf 128654538801323)) (node (lf 136904298930391) (lf 84664811470860) (lf 136904298930391) (lf 136904298930391)) (lf 3490077) (lf 9150611967044938924060)) (node (node (lf 1387139475112869908) (lf 1008918475173527628) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1876069) (lf 909828284765110292) (lf 1876069) (lf 1876069)) (lf 3277145) (lf 8855473077860397006892))) (node (node (node (lf 2214731789) (lf 8412553067204515938358) (lf 2214731789) (lf 2214731789)) (node (lf 55531042054213) (lf 16441966604) (lf 55531042054213) (lf 55531042054213)) (node (lf 974899) (lf 828759092217905188) (lf 974899) (lf 974899)) (lf 112155286831115)) (node (node (lf 1318945) (lf 1116994970222919738) (lf 1318945) (lf 1318945)) (node (lf 6107586579) (lf 1130514568285077542) (lf 6107586579) (lf 6107586579)) (node (lf 1040505) (lf 8781623053369664536624) (lf 1040505) (lf 1040505)) (lf 9150404801462079504412)) (node (node (lf 103365905588394) (lf 1026943867054456896) (lf 103365905588394) (lf 103365905588394)) (node (lf 9224371956933029675162) (lf 104457765683212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440941) (lf 810742499382820908)) (node (node (lf 93696104730988573316399126) (lf 9150566961834990714964) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577781959) (lf 91264028819478) (lf 16577781959) (lf 16577781959)) (lf 3506533) (lf 837768491032854580))) (node (node (node (lf 84023517546408279781031942) (lf 1116992771199598646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 180324806475844) (lf 138001057775636) (lf 180324806475844) (lf 180324806475844)) (node (lf 1859795) (lf 118753161936932) (lf 1859795) (lf 1859795)) (lf 981896874993221643)) (node (node (lf 6778298403) (lf 1035930177333149754) (lf 6778298403) (lf 6778298403)) (node (lf 1761367) (lf 1130507972423172152) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 8191327250706466537534) (lf 3260675) (lf 3260675)) (lf 1035913683047809052)) (node (node (lf 7449600047) (lf 128651317035072) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701911) (lf 972878680487821324) (lf 69825498701911) (lf 69825498701911)) (lf 3391803) (lf 1026915279751872556)) (node (node (lf 4362543157) (lf 8412724221582542372950) (lf 4362543157) (lf 4362543157)) (node (lf 1630361895557480490) (lf 999903577189629974) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424627) (lf 918833285130944564))) (node (node (node (lf 119859250970779) (lf 8634040096878999814198) (lf 119859250970779) (lf 119859250970779)) (node (lf 182524098199564) (lf 1130496975293464602) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798679) (lf 7969822193439333613606) (lf 7986798679) (lf 7986798679)) (lf 125352782102539)) (node (node (lf 3825524773) (lf 963882476215304256) (lf 3825524773) (lf 3825524773)) (node (lf 53332287348821) (lf 84664140333068) (lf 53332287348821) (lf 53332287348821)) (lf 3178773) (lf 8043744272225569259548)) (node (node (lf 4362477585) (lf 1117015860944044104) (lf 4362477585) (lf 4362477585)) (node (lf 1843297) (lf 972862187813158932) (lf 1843297) (lf 1843297)) (lf 3490121) (lf 8855392013067104190508)) (node (node (lf 105015911211163) (lf 9150639022727563657306) (lf 105015911211163) (lf 105015911211163)) (node (lf 15906480301) (lf 7969786158045244817434) (lf 15906480301) (lf 15906480301)) (lf 1080949679992307723) (lf 954862085505450036)))) (node (node (node (node (lf 614411) (lf 1035926878798266420) (lf 614411) (lf 614411)) (node (lf 105015844192414) (lf 1080990362862747750) (lf 105015844192414) (lf 105015844192414)) (node (lf 1080995317645164718) (lf 7453277327278972731424) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026920777309929483)) (node (node (lf 2080595991) (lf 102259413745722) (lf 2080595991) (lf 2080595991)) (node (lf 16175079631) (lf 1130525562998865952) (lf 16175079631) (lf 16175079631)) (node (lf 2007277) (lf 7010591507102250238000) (lf 2007277) (lf 2007277)) (lf 8412526031313100505116)) (node (node (lf 1417261) (lf 1035945568885194816) (lf 1417261) (lf 1417261)) (node (lf 15101272277) (lf 828746997589819404) (lf 15101272277) (lf 15101272277)) (lf 3244321) (lf 9150638988642703196188)) (node (node (lf 1098981675520925874) (lf 1026932873683042380) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1603336999258325028) (lf 855768595756695574) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490139) (lf 1053936879261270060))) (node (node (node (lf 1812111379) (lf 9150422830154240180278) (lf 1812111379) (lf 1812111379)) (node (lf 47833655337027) (lf 138000520839180) (lf 47833655337027) (lf 47833655337027)) (node (lf 1666396739890462770) (lf 972874282441244708) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 119852807749643)) (node (node (lf 10625756950164884652048) (lf 9150539925943575281722) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1744981) (lf 1130504672948715562) (lf 1744981) (lf 1744981)) (node (lf 991345) (lf 7969849224932702535736) (lf 991345) (lf 991345)) (lf 8043618171436002656284)) (node (node (lf 129754989961386) (lf 1117015860944044096) (lf 129754989961386) (lf 129754989961386)) (node (lf 14832853205) (lf 828753594659684364) (lf 14832853205) (lf 14832853205)) (lf 3309873) (lf 8412535047308448284716)) (node (node (lf 9076653869361651925158) (lf 9150593983432754987092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16175128805) (lf 909820588183601174) (lf 16175128805) (lf 16175128805)) (lf 3457383) (lf 98960878862388))) (node (node (node (lf 1777849) (lf 100064014434358) (lf 1777849) (lf 1777849)) (node (lf 58829979639883) (lf 137999446966294) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040053) (lf 1071975465952673828) (lf 2040053) (lf 2040053)) (lf 1080976068271767563)) (node (node (lf 55528894341157) (lf 1116994970625966138) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106488855) (lf 1103500668310323256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 8191327257303536304202) (lf 3547567) (lf 3547567)) (lf 85770363207708)) (node (node (lf 16040468655) (lf 1035940071326974024) (lf 16040468655) (lf 16040468655)) (node (lf 105784551419033653416149022) (lf 118753161936908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3522875) (lf 1116987273641459756)) (node (node (lf 12416639157) (lf 9150621006130030886998) (lf 12416639157) (lf 12416639157)) (node (lf 9224444023324234498218) (lf 6789122479731647971354) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408249) (lf 1008905279020531764))) (node (node (node (lf 18143888187405) (lf 8486484158687564480566) (lf 18143888187405) (lf 18143888187405)) (node (lf 1695823) (lf 1130512368456482842) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 7453340380972290916390) (lf 16712130775) (lf 16712130775)) (lf 128651317035019)) (node (node (lf 162731479318564) (lf 1035940071326974016) (lf 162731479318564) (lf 162731479318564)) (node (lf 66526963769431) (lf 93461307097100) (lf 66526963769431) (lf 66526963769431)) (lf 3162391) (lf 8855401011470265925660)) (node (node (lf 11879694508) (lf 125352782102600) (lf 11879694508) (lf 11879694508)) (node (lf 15101321433) (lf 891800691847462932) (lf 15101321433) (lf 15101321433)) (lf 3490125) (lf 8265105209906579554348)) (node (node (lf 9224227823600260169882) (lf 8486529217773582450784) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69826572574827) (lf 7453340374375221149722) (lf 69826572574827) (lf 69826572574827)) (lf 94562295316491) (lf 8634040095779488186420)))) (node (node (node (node (lf 9887797121270329483274) (lf 1080962875072053300) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 35738356228129) (lf 1117024657439916144) (lf 35738356228129) (lf 35738356228129)) (node (lf 16175194349) (lf 8781541979780278698016) (lf 16175194349) (lf 16175194349)) (lf 102258876825611)) (node (node (lf 6375596055) (lf 981886979388473402) (lf 6375596055) (lf 6375596055)) (node (lf 16107962574) (lf 134702522892324) (lf 16107962574) (lf 16107962574)) (node (lf 1941693) (lf 7969822198936891752496) (lf 1941693) (lf 1941693)) (lf 819740898383806492)) (node (node (lf 26941055082509) (lf 117656200593472) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232909840411) (lf 909811792090447884) (lf 52232909840411) (lf 52232909840411)) (lf 3408169) (lf 6715425585324827770924)) (node (node (lf 134153036562613) (lf 1053954471447314508) (lf 134153036562613) (lf 134153036562613)) (node (lf 61029808136231) (lf 909815090625380374) (lf 61029808136231) (lf 61029808136231)) (lf 3277151) (lf 7822239241346715402292))) (node (node (node (lf 1243022086335799314) (lf 954863182198341686) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 98530627489893313900199942) (lf 138002265882636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 972878680487821348) (lf 2007219) (lf 2007219)) (lf 128649974513675)) (node (node (lf 10805829789) (lf 9150566947541339553850) (lf 10805829789) (lf 10805829789)) (node (lf 1531272257522515988) (lf 1130525563669954602) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 925761) (lf 8781541992974418231352) (lf 925761) (lf 925761)) (lf 837755301054070812)) (node (node (lf 3288719399) (lf 1080989262411497536) (lf 3288719399) (lf 3288719399)) (node (lf 15101305037) (lf 972868784883023884) (lf 15101305037) (lf 15101305037)) (lf 3473717) (lf 8043618180232095678508)) (node (node (lf 1107989974220161190) (lf 1026937271729553492) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16108011748) (lf 891809487940616214) (lf 16108011748) (lf 16108011748)) (lf 3441003) (lf 981883680853590068))) (node (node (node (lf 85231410240267290920763402) (lf 918834387998048310) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 119860593524939) (lf 138001460477974) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023543) (lf 792724798446108710) (lf 2023543) (lf 2023543)) (lf 116556688949259)) (node (node (lf 88859811120685952352403462) (lf 119852807815232) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 122609976631495) (lf 1130514569895690302) (lf 122609976631495) (lf 122609976631495)) (lf 3244301) (lf 918820094346887196)) (node (node (lf 12819226791) (lf 1035944469373550664) (lf 12819226791) (lf 12819226791)) (node (lf 123710025162911) (lf 999917870841004044) (lf 123710025162911) (lf 123710025162911)) (lf 3178821) (lf 1116987273641525292)) (node (node (lf 136351858475188) (lf 1117010363788755030) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906726117) (lf 7453205266386399789082) (lf 15906726117) (lf 15906726117)) (lf 3539321) (lf 7822338320538517733428))) (node (node (node (lf 1279039888305586188) (lf 8412724203990356328502) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7449731143) (lf 134700912115744) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 1071947978161815590) (lf 16577650871) (lf 16577650871)) (lf 6641602571436743295004)) (node (node (lf 58827831894059) (lf 963886874261880896) (lf 58827831894059) (lf 58827831894059)) (node (lf 66526426865737) (lf 4563566604) (lf 66526426865737) (lf 66526426865737)) (lf 3293463) (lf 9150566931048665137180)) (node (node (lf 3691421747) (lf 128651317035080) (lf 3691421747) (lf 3691421747)) (node (lf 1013431976714764448) (lf 4563697684) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3424597) (lf 9150566939844758159404)) (node (node (lf 12685058221) (lf 1035951068054077536) (lf 12685058221) (lf 12685058221)) (node (lf 69826438324303) (lf 8781559990880253329434) (lf 69826438324303) (lf 69826438324303)) (lf 1080958476085461003) (lf 8634058110177997701172))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 8634085131775761973300) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 35738356244535) (lf 1035953267077333092) (lf 35738356244535) (lf 35738356244535)) (node (lf 132507192090799) (lf 6789149504627947126816) (lf 132507192090799) (lf 132507192090799)) (lf 1053941275965161483)) (node (node (lf 120958896808090) (lf 1026920779055136822) (lf 120958896808090) (lf 120958896808090)) (node (lf 1958095) (lf 1130500274231050272) (lf 1958095) (lf 1958095)) (node (lf 1121531563521802424) (lf 8781623047872106397734) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 8412490002516081475612)) (node (node (lf 129205167038635) (lf 1053958868151468096) (lf 129205167038635) (lf 129205167038635)) (node (lf 123709622509781) (lf 130849265844236) (lf 123709622509781) (lf 123709622509781)) (lf 3277083) (lf 9150593952646429409308)) (node (node (lf 12550856883) (lf 954875279644983372) (lf 12550856883) (lf 12550856883)) (node (lf 15504023779) (lf 909818389160312852) (lf 15504023779) (lf 15504023779)) (lf 3408215) (lf 8486529189186280128556))) (node (node (node (lf 1695903) (lf 7896044233139708969014) (lf 1695903) (lf 1695903)) (node (lf 5033730115) (lf 137999044263948) (lf 5033730115) (lf 5033730115)) (node (lf 16175177905) (lf 972868784883023908) (lf 16175177905) (lf 16175177905)) (lf 1080966172666970123)) (node (node (lf 14966579355) (lf 1080966172667019322) (lf 14966579355) (lf 14966579355)) (node (lf 6107619411) (lf 1130496976098770982) (lf 6107619411) (lf 6107619411)) (node (lf 8523604031) (lf 8781541988576371720240) (lf 8523604031) (lf 8523604031)) (lf 8486322014807327686684)) (node (node (lf 1351106279510409228) (lf 1080983764853276736) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610245066907) (lf 891800691847462924) (lf 122610245066907) (lf 122610245066907)) (lf 3260715) (lf 8412526040109193527340)) (node (node (lf 34638307581975) (lf 9150548947436481200212) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504007367) (lf 792724797103849494) (lf 15504007367) (lf 15504007367)) (lf 3391845) (lf 8855256909476329340980))) (node (node (node (lf 10256777031044682629126) (lf 1035927976698970166) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 126458200178887) (lf 137999446966292) (lf 126458200178887) (lf 126458200178887)) (node (lf 2056419) (lf 972881979022753828) (lf 2056419) (lf 2056419)) (lf 128649974579211)) (node (node (lf 2885984291) (lf 9150611983537613340730) (lf 2885984291) (lf 2885984291)) (node (lf 134154915848402) (lf 1130514568956166192) (lf 134154915848402) (lf 134154915848402)) (node (lf 3219847) (lf 8191246185913173721150) (lf 3219847) (lf 3219847)) (lf 981870486714056732)) (node (node (lf 7449468971) (lf 126452293746752) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 909823886718533644) (lf 1826911) (lf 1826911)) (lf 3424567) (lf 963864884029161516)) (node (node (lf 4362543159) (lf 1080980467258097748) (lf 4362543159) (lf 4362543159)) (node (lf 1630363545429098570) (lf 1071957873766367254) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3482023) (lf 1080962874132135988))) (node (node (node (lf 119857371906203) (lf 954863185017077814) (lf 119857371906203) (lf 119857371906203)) (node (lf 1679437) (lf 1130491477735243802) (lf 1679437) (lf 1679437)) (node (lf 8523800679) (lf 828753595465138214) (lf 8523800679) (lf 8523800679)) (lf 123153758814219)) (node (node (lf 126456052433063) (lf 136347495497792) (lf 126456052433063) (lf 126456052433063)) (node (lf 1108007568621101254) (lf 1130534361910591562) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3244303) (lf 8855392004271011168284)) (node (node (lf 35737416622125) (lf 1117010363385823304) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008928926708908190) (lf 84666958954516) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3293511) (lf 7896161321232462676012)) (node (node (lf 1414164371814629402) (lf 1026940570264436826) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 16175177901) (lf 7453232287984164061210) (lf 16175177901) (lf 16175177901)) (lf 3383707) (lf 8412670159695316156468)))) (node (node (node (node (lf 106507) (lf 9150611980239078457396) (lf 106507) (lf 106507)) (node (lf 96111964126363120197550110) (lf 1117018060370149476) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1080995317913796814) (lf 7969741125347505913888) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 100059853537291)) (node (node (lf 2214846487) (lf 1053942376819408950) (lf 2214846487) (lf 2214846487)) (node (lf 14966972615) (lf 1130512368859136032) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 7969903260431649685546) (lf 2056429) (lf 2056429)) (lf 7822230220953321111580)) (node (node (lf 1053944579064430763) (lf 981902372551442496) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 15101272279) (lf 747682203089190924) (lf 15101272279) (lf 15101272279)) (lf 3522845) (lf 1026906485403975708)) (node (node (lf 11363446580124630417428) (lf 8486529206778466173004) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 195719848542276) (lf 891817184522125332) (lf 195719848542276) (lf 195719848542276)) (lf 3359067) (lf 9150620983040286703660))) (node (node (node (lf 3288473613) (lf 8486340043499488362550) (lf 3288473613) (lf 3288473613)) (node (lf 55531042086981) (lf 16844619788) (lf 55531042086981) (lf 55531042086981)) (node (lf 811091) (lf 96761587040292) (lf 811091) (lf 811091)) (lf 116553870213127)) (node (node (lf 35736342749213) (lf 102263037689914) (lf 35736342749213) (lf 35736342749213)) (node (lf 14430150867) (lf 1130525563401519142) (lf 14430150867) (lf 14430150867)) (node (lf 1040497) (lf 855785088834060344) (lf 1040497) (lf 1040497)) (lf 819740902544556060)) (node (node (lf 1062952877965025450) (lf 1035951066443415616) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 9224371956933029609626) (lf 4563697676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457325) (lf 819749694476828716)) (node (node (lf 105015777091763) (lf 981901275455766612) (lf 105015777091763) (lf 105015777091763)) (node (lf 15503777959) (lf 909818389160312854) (lf 15503777959) (lf 15503777959)) (lf 3539301) (lf 8264979113515059462196))) (node (node (node (lf 1515681) (lf 100064014368822) (lf 1515681) (lf 1515681)) (node (lf 180325813133380) (lf 134704670638100) (lf 180325813133380) (lf 180325813133380)) (node (lf 1859763) (lf 130849266237476) (lf 1859763) (lf 1859763)) (lf 1008918473160097803)) (node (node (lf 3557138469) (lf 9150639005135377612858) (lf 3557138469) (lf 3557138469)) (node (lf 48934106587159) (lf 134702522990648) (lf 48934106587159) (lf 48934106587159)) (node (lf 3285391) (lf 972886377069330500) (lf 3285391) (lf 3285391)) (lf 1053928081825726492)) (node (node (lf 11879702699) (lf 1117024657037197376) (lf 11879702699) (lf 11879702699)) (node (lf 52232909938767) (lf 891817184522125324) (lf 52232909938767) (lf 52232909938767)) (lf 3440955) (lf 1035922479140831276)) (node (node (lf 66524816023605) (lf 9150593984532266614870) (lf 66524816023605) (lf 66524816023605)) (node (lf 13355938164155175485482) (lf 909835981346619414) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506547) (lf 954862082686779444))) (node (node (node (lf 18143888236565) (lf 9150548930943806783542) (lf 18143888236565) (lf 18143888236565)) (node (lf 1495237412451287052) (lf 1130500273828397082) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986798647) (lf 8191183122324250886182) (lf 7986798647) (lf 7986798647)) (lf 126452293746699)) (node (node (lf 3825606695) (lf 981896874993221696) (lf 3825606695) (lf 3825606695)) (node (lf 48934106603593) (lf 87963077869580) (lf 48934106603593) (lf 48934106603593)) (lf 3195157) (lf 8265105201110486532124)) (node (node (lf 7583834161) (lf 123153758814280) (lf 7583834161) (lf 7583834161)) (node (lf 53332690018337) (lf 828750296124751892) (lf 53332690018337) (lf 53332690018337)) (lf 3375437) (lf 9150539918246993887276)) (node (node (lf 9224227824150620029098) (lf 1053962168028708954) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8855504637150434525356) (lf 7453313352777456877594) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 85770362912779) (lf 8043744285419708792884)))) (node (node (node (node (lf 42334217805837) (lf 9150639001836842729524) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015844126878) (lf 1117019159881777254) (lf 105015844126878) (lf 105015844126878)) (node (lf 1076488969238724782) (lf 7969786161343779700768) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1080963973643681803)) (node (node (lf 4228112411) (lf 918836583665762362) (lf 4228112411) (lf 4228112411)) (node (lf 16175079629) (lf 1130534359092019232) (lf 16175079629) (lf 16175079629)) (node (lf 2007261) (lf 828759093023277104) (lf 2007261) (lf 2007261)) (lf 9150395794262824747036)) (node (node (lf 26941055131685) (lf 1053959967663112256) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711885013) (lf 855768595756695564) (lf 16711885013) (lf 16711885013)) (lf 3277089) (lf 1053928083168247836)) (node (node (lf 1098981675520925874) (lf 9150621000632472748108) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 195719848296484) (lf 909811792090447894) (lf 195719848296484) (lf 195719848296484)) (lf 3539291) (lf 1080958477025542188))) (node (node (node (lf 1812127763) (lf 837769594705231926) (lf 1812127763) (lf 1812127763)) (node (lf 47834058006599) (lf 134702522892300) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023669) (lf 855785088431357988) (lf 2023669) (lf 2023669)) (lf 123151745286155)) (node (node (lf 87046201075363972919820304) (lf 954865384040333370) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933972369429) (lf 1130507971483648042) (lf 48933972369429) (lf 48933972369429)) (node (lf 991329) (lf 8191210153817619808312) (lf 991329) (lf 991329)) (lf 8264979100320919928860)) (node (node (lf 129754989985965) (lf 123153758814272) (lf 129754989985965) (lf 129754989985965)) (node (lf 14832853197) (lf 855775192826560524) (lf 14832853197) (lf 14832853197)) (lf 3375413) (lf 8486322023603420708908)) (node (node (lf 1107989974287311026) (lf 1008922873220038740) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16711999717) (lf 972870983906312214) (lf 16711999717) (lf 16711999717)) (lf 3539303) (lf 918833285130879028))) (node (node (node (lf 14497022112) (lf 7822338321638029361206) (lf 14497022112) (lf 14497022112)) (node (lf 58829979607107) (lf 16441966614) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 7453250308979743342630) (lf 2007269) (lf 2007269)) (lf 1117004865827602443)) (node (node (lf 3691372583) (lf 112155286896704) (lf 3691372583) (lf 3691372583)) (node (lf 52232641372183) (lf 1130525564609478712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 8781623067663315697738) (lf 3383707) (lf 3383707)) (lf 954848888547246108)) (node (node (lf 11745452199) (lf 112158642372680) (lf 11745452199) (lf 11745452199)) (node (lf 105785658228184424395685918) (lf 122052099473420) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277119) (lf 94566456229932)) (node (node (lf 136901614297269) (lf 1035945570495938646) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224444023324234301610) (lf 7010483408616565243930) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251) (lf 1080962874132201524))) (node (node (node (lf 1279039888305635348) (lf 8634058111277509328950) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 7969849215037097885734) (lf 16712130743) (lf 16712130743)) (lf 1117024657037197323)) (node (node (lf 162731479400484) (lf 1053954470104891456) (lf 162731479400484) (lf 162731479400484)) (node (lf 66526426882121) (lf 96760244633612) (lf 66526426882121) (lf 66526426882121)) (lf 3211543) (lf 9150548916650155622428)) (node (node (lf 16107577518) (lf 1117019159478976584) (lf 16107577518) (lf 16107577518)) (node (lf 15101321377) (lf 909815090625380372) (lf 15101321377) (lf 15101321377)) (lf 3539277) (lf 8412679162496524402732)) (node (node (lf 12685107381) (lf 9150612004428334268512) (lf 12685107381) (lf 12685107381)) (node (lf 69826572574823) (lf 7969849208440028119066) (lf 69826572574823) (lf 69826572574823)) (lf 918828887084204043) (lf 8855401024664405458996)))) (node (node (node (node (lf 81000834017453136398098442) (lf 1116991672091082804) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 35738356162593) (lf 16844488716) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974511) (lf 828753594659684388) (lf 1974511) (lf 1974511)) (lf 102259413696523)) (node (node (lf 10805829787) (lf 1008908577555349562) (lf 10805829787) (lf 10805829787)) (node (lf 16107962572) (lf 138001460477988) (lf 16107962572) (lf 16107962572)) (node (lf 1810621) (lf 855780690787549232) (lf 1810621) (lf 1810621)) (lf 7822239228152575868956)) (node (node (lf 11068262641749675245580) (lf 1008926169741606976) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1558297154224275530) (lf 972862187813158924) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457321) (lf 810742495222071340)) (node (node (lf 1499191) (lf 1117004866230616140) (lf 1499191) (lf 1499191)) (node (lf 13208400242012121219142) (lf 972865486348091414) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3318163) (lf 8043600170231632674868))) (node (node (node (lf 1243039678521843730) (lf 963870381587300406) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 98531217821735768159698950) (lf 134704670638092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056439) (lf 999900278654697508) (lf 2056439) (lf 2056439)) (lf 131948912050187)) (node (node (lf 15100813471) (lf 981886981804605498) (lf 15100813471) (lf 15100813471)) (node (lf 1531270608053633044) (lf 1130534359763107882) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 794689) (lf 7969903268128231079992) (lf 794689) (lf 794689)) (lf 85766739329052)) (node (node (lf 4228259887) (lf 1117018059967332416) (lf 4228259887) (lf 4228259887)) (node (lf 15101304989) (lf 891806189405683724) (lf 15101304989) (lf 15101304989)) (lf 3506485) (lf 8633913990591875072044)) (node (node (lf 1515577) (lf 9150621005030519259220) (lf 1515577) (lf 1515577)) (node (lf 16644882660) (lf 972874282441244694) (lf 16644882660) (lf 16644882660)) (lf 3457387) (lf 1008905279020466228))) (node (node (node (lf 85232590831888008332066826) (lf 7896161326730020814902) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 128656686547147) (lf 138002265882646) (lf 128656686547147) (lf 128656686547147)) (node (lf 8523817079) (lf 7305703377987562766374) (lf 8523817079) (lf 8523817079)) (lf 1053962166686400523)) (node (node (lf 127005875364007) (lf 123151745351744) (lf 127005875364007) (lf 127005875364007)) (node (lf 9076798002144061571270) (lf 1130525565012131902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685) (lf 7896161312436369653788)) (node (node (lf 16040452263) (lf 1053958868151468104) (lf 16040452263) (lf 16040452263)) (node (lf 122610245099727) (lf 111055640641556) (lf 122610245099727) (lf 122610245099727)) (lf 3260741) (lf 7822338316140471222316)) (node (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (node (lf 15906726093) (lf 7969714100451206758426) (lf 15906726093) (lf 15906726093)) (lf 3187075) (lf 9150503893848021368884))) (node (node (node (lf 103364831715482) (lf 8486511180285328752694) (lf 103364831715482) (lf 103364831715482)) (node (lf 7449862223) (lf 1103473178908606496) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969885243834116915238) (lf 2039929) (lf 2039929)) (lf 774704902110019612)) (node (node (lf 90067113590792198824411146) (lf 981901273039798336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 66526963769417) (lf 108856348934156) (lf 66526963769417) (lf 66526963769417)) (lf 3326231) (lf 981870489130188828)) (node (node (lf 3959857203) (lf 131949851967560) (lf 3959857203) (lf 3959857203)) (node (lf 1859683) (lf 118753161674772) (lf 1859683) (lf 1859683)) (lf 3473749) (lf 981879285223211052)) (node (node (lf 12685058205) (lf 1053965466563592288) (lf 12685058205) (lf 12685058205)) (node (lf 69826438291535) (lf 792721498568949792) (lf 69826438291535) (lf 69826438291535)) (lf 94566456066059) (lf 9150566944242804670516))))))
set_option maxRecDepth 524288 in
private def p20615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12340648d689b1b0bb405a43b18762105a6c5cab703462ad26c4cadd03462b4a69cc27f1a71361e245848d10f608244144a8f9522341c5474d85806e025400981e1034e01746bd8d838a6a14126b1cd63114934fe00380231a7e1312275c4eb01fe14a62cf85289b0300a414e4421884205da209c155082535fe27280229afb2acc0f08ac29af700dc0224d7983c203fa403c807004514e62f185388f2b05440ba47518f2a12cc3a84819829e044a3e2c81909661f126bbc4b3129535d6244848d19e115362f1854c9ae714d428a4d678b8a149a522c15314e1152e2a58a448feb14a42cf84e08a971fd4027854a94f30544538c42902ed152e249849101061fd42a581d9143e122436784b90e291ff6257894c8feb124c248848914e21fd40e681d10ffa0144041894b0d9e0c5c01d89068ffb10e421f8489090e252a3fac44b092610e40cb84890fea205c25688188feb122c24487fd103210e421f848706220c643fa836106a229e2678c1570225223e0a880e090db14f428fc5c70a3d2126044806a8ef71dec05b48078b8a13a22a5c54b1ac635aa209c4230825134e26985808a971224246854b19e212cc452454b8912152c42484930872112c0cd886d0a961224246880704261f145668a9f03ba034c49d83bb095e2522403c439087e12240df81cb0386205c24383190962201a436c54b091225322a5c489091a084c4368acd111e06040f3854b0bce14dc25c8d6703b612cc40c818b01a6282c1dd8d649acf12242598a1a93ff12fc4ff488f8912359a436c48d042610e4245843f091206fc0e981c7111a223c43b848706220c64436836106a22b7a6b8c4eb004515ee2f1857a9adf05fc0c64d6d82fe079a6b4c113156d358e244848d1ad2358c6784d6b891212344528d69891235a4103820d129935a6244888f041221226b3c4b3111d359625e8a189ac7082c4184d6182fe062a6afcadd04f22b826aec489091a04426adc4b9143535660c0820d03cd291e53683c514ed289e143802a943f291c6ac8a1f00de289a6acc07500e22912523ca4714ce01cc5154d57883e104a6aac4890822105c20c827502e1353e0bf8d4e9a67008c69f8522953334cc3cc4a2f953228bc5194d538916122455d8d0715712a6608e811915313546004802309a201326a7c18b1a3a079a6a6c5e70a95352e4a584ad129928be08b8a2e8a7314e40c544db8bc2136a6a1c4351a8616926a3c5e10a4535162498491010d139e27380228ac717442b14ac58916122413c827d158e341c56244c38012130a0b8c171004534f600480449a770a04015468589a2008a261c4c3004514d62e884f889a313e42e884e68987130c274417189d605c4268853489eb00440098a6c899f177c27a44cb8b8a141a263c0d31399130e26784fb00890ba604a804481fb290c1748d451a762a5c0168153001e124c2488d47157e1a1405480a515d2298c53d808500e200dc0048d391a7a1224265802302862ac4070819f008a13d427b84c3098e144428180b500be01741a580fd0e2d35262f085029a8f0ba46a28153091a12240894d458926123c09b4d3f8bc2139269dc0a1091a2a960a9821694a3144405a44cb806e0024265477b804634ec28842e994a20ba40ba8aca85d334fc55f877b05d1132e27184e509ce130c26384cb0a22140c27c80b500be0d240234a519a7e2afc174815315961dee08b8aa48a3313ec2e285188ee7144c277c5e109dd0ba61748685891a1a1410b42e985d229443bd468582ba054c5588acb01d62a92174c48b0912112421f80a9014a02845748a630d0a2b9c6838ae305d20b5c3b94d438bce17223bdc48b0912112421f80a9014a2ba45318a7b063a2b9c6838ae305d20b5c3bd4d3f891a122469f4d4189a2146a528c4930922122c2448449087e02a405280a115d229ec54b8351063a29445738d0705d2021434145bb8bc616ea69fc159021d34f60478a629a77177c271468594f62a5c52884930922122c18e80850d0929460378a509a73122c244827b04ee34de5718d0715cd34d62568d3389721d5a698c48f1a5f111c21c83989a5b1e64695c4b30ea934a6246848b00d908562468213842a00941094549804e085a26ac4d50a91347668e854a89a7134c2ed4d2780b601da692c5e30a71348e236823905b134860fd8d1e8a87179c2a14d1f88aa06140ed8196858b1164157830b06860b1268ec5e70a6d346e15282bc9a3305f406c81a88b9b173421a4d178a1615f62eb857c8b1f1e2c259874c89af135c2c7831e9a2b16542d185529a2715e4688c5e70b1d161616c85790bce1612687c50b0a77175c29d4d0d82ae0432685c46b041606a2684c2ef19470a8c15d4b5596aa04746514d07851209920f9c48d03f207ca682c48d03e5340e1218479048134062b283ad8b8a13ea1d3c243074e0eb42294cff83ee06140ca42e188f20b84144824299fb0a241204cfb8882113417145998bbe166267cc75703f222aa67bc75503f222a267ac37719e70a1414e4cf189121234468436585120972173c2e708860b821b0c365004e0d82677c283053933b60518377050a0d9a675c283048533a6141824099cf0d1410084a099cb0d1425045a78bc6169a671c33d0941338612983228bcb179c2f24cdf8302081c0f240e982ae03a266ec0d9038e03ca66dc2390495) (ReplayFast.packedGroup 6 0x2dc5568ac715ce2a44005821f0062104c07f8ae5158e2a440188011092612442458489147a0214099807100521b54367836707fa0db43bd40ff95222b9c04b80110916123469c84a9004624ac45584e300b6177c28880b2816f013405c80ff02b602dc27d45e9834e1296252884e816f3694249849109160214099802906ce0dac1b682cd016e2a0454b8a8f145600bc5718a54816f025c008821f00621aa451880710bd202da354c0970022002c05b8071148609e441440b78916122405b44fb8172124c248808509f6124c2488085152e2a5450f8d9889f7087c27d860d14821a6e03884a50da913ee2458ae914860c7403886c682b736945548a87158a1834564848b146a00b4099802906d60b3435441338926123c244848d026e043a07fc04d0172124c0ad8491091e123409980850d361cf427d804d1b4a122c14280fe8d3736945538a831466002c10f80710d361cfe25886d482b72acc4688aca8173122405c815b091a044a05cc0b9004e12240128d568e7b2a046cf8a308c1b0c7456f40b9809a112c21f848d01722b1c55d81e10826013c0da8ad31b6617ce10d88208827104c54844eb861e0df2209cabb158e124c247848d1b4102e6026848b017233b4306880703c201346d280970022124c245848f091212340998413023200bc39e85f30e7e0c7412a8aaf004603242754807891633b430dc293159118362458ced05262af205cc287009a369404b801109161224246860d154e2aa454081e1043e00c430d88a5113a095418e8023155e138c1b385df06da02e2306c04d050e369424584fb01ff0d9c1b5836d059a002c04b8011092612442478489091a04cc042869b03c20324403860d106228ac08c802f0e7e03fc12a8d32906307843068489091a087c0188d95114a046412a882995c6288a403c1e1059a122c244848d150e28d401680710d721ad412a86a995c6296a34dc0970022122c2448ab314662a0c038802f043e02de05b86cf0d8e145c12a88068bc713a401144fb809a124c248848f091a04cc04284fb03c2178c306831d152a367c520460d8916123444e873d043e046451545e3891612345438a35159201c418e86b489f7122c5598a3315062af4038821f063a1b1a209ca4105270c74027844b087e06d445f404d89121234026802505263644089854a852701340128489091a0a4c6b482931b22357c07e8d93009a2aac6c78add082608cc045844b087e0f140de84fb0bc6002c0088a39005a008c27285e10a46040408d8a9e89f72974245848901562b6c43b81a5009e2b32149c04d004a112c21f8489091a36441498aad037a297c0d384fb02262aea27dcae7091212340f0883710620fd42148832852701340128489091a044c02682930146364427d451b8016361227dc44b087e06f424984910912123404284fb03c2146c2cfc3c51ac5146e2468ab1152e290c53181a700e21a6a27dcabf154e28cc52c8a83034e01c425286ae8527112c21f81bd1b22104c119804d004a122424681130a36078414984fa8a372afc5538a59034e354a27dc48b091212344188829078a34da209c43f009a009c2098a4684af07846d4404d8912123440c804c82930a14015404d809a2a2c5298a72809b13d4249844b087e123c24481bd1b22152c55c8d31009a2b7455580fd14ba0f140a481a5159a013c6a28a1f026a2a7c51c811b0d1105262458489091a20c443b805b1a8a1aa2026c44b087e06f40a4848b091212340f08257155a297c573800b019200dc0d38837106212a41fd8ae501ba0a3c1b5851b059a167c27e804c84af112c21f81bd0466095c6d681a711a2298a149c8bf063a29840d38aae84af07842458489091a18344148831063a36bc1e28257006e2ac4574829301920dac166804d09f61714266c4cd000d34c66c88d309b6b1a6c10586b09b5b23445584ab99b22152c225843f037a05242458ab715762a9c52c8abf034e09e455c82331aa60a3c1b582cd15c633b4541802d1465354e2458abd1aa612a443d4ab9957e111c21f8ab9076636b425288889a6310fc523c447076634c22a5ca470a9534c62148d31077905260a4814502862aaa0a4c149156d36ce55681a115a513ce2e284f294a7026c5294daf9b5e298a6d8cac715660f145654daf878a29626d6cabf073a2a9a0a4c149154d3646143841295bf112c21f81bd117d2b165628aca917f22fc6c84a8b812e0234545809701322b7a6d5c14f005502e628880b889a3008c26880469517122c6768a8a9b530f144184d5182a200aa1d8c15f07612b8e04b80111aa10a4e147829315c5368e0af8da29b4f0a141b54da5827e052455444138912104a6a8c037034e3542570c103000a017207ec0fd15c1368e14384891aad368651e81331b3f04646ca4d9d891a12240ad81129b3712fc49548d183c2122424688d094c3298418e8a5e9a6f2ba418e848b091234da56dc48b09122b6c56f8d07063a2b726a9cd53063a2af2523ca4714f5366624584a9063a1bfa468c3c5094a23421d8c489076127be25989ee9b2f138c0114d95843e078439d4d939b26052c0a68aaa9b272ac40a48ae0951f122c244827904fa2a3a6c3c115021d178e05180a91515172e2f185cb086922fe245848d1b0e081c10588be9b23122c24688411256083444e420f83c2083a6c7c0250912)) (q (ReplayFast.packedGroup 6 0x7c62b8b3b17ce162460680710b4631ac016821d18ea054c612802d0236051c2108c84843b05140f0821d069d168e59d802d00e2023462b85bf18ea054c0ba811500aa2e1c6408baf006a168c00c8c830152167a2dfc5bf170d162659d8c57170e00d4039804f18d616fc63a815301422ebc04a85890a0a01740ef82168b1300d427885350b1116fe0dd80c7184916760a98574869f02341a745758152052200fc01f18c2167464d80ed1865095e05a801b022f136c289401f822e167400f825684ab0694174411987b60f6200fc1170b3a095408b80c9027a16fc08c81010a52138429384e3005e004c0058575011a01c405a8d71003e0db413a8267053116fe08b859d01de2d2a2dcc28f048116d666b827f19a916762da8c6117d632245a38143009e3054038802d1866046e08d859c8b6b045c2da85bf027a2fa458e80c916d600c403a85b88b8f05fc0f245bf8b7e03ac61545bf819204f407585be8b8b12fc05945bf966200c403885b9823216522dac5b5009e2f722dac575009e304208bcbe7022e315a2d8c283053116ae21284a08b53115425045a386de0b4c05a8d73008d13b626784ec8b430ae401f4575822e032409d85a11652046401781010a5213842ba45a181de032409d804f16962e3408c802f00e616520cbc05d032e040a2c6c4c90a6d15d659483b1003104c60398018825b04c424e812c822f163460681170ae9167e01b808d09ba136429a81331a7a01740cf81df04211676063859580321fd40804117811a01545d78b87190200dc0378c25006204ec08b80c70202149429384f10a6a138c01f8d8d008d163659d8119005e2e1c0398035003213742788535009e31ac5d7858985d2070c01e45818a8614da2bacc6b01e230920ddc073006a083a0d9c1b3088a06ea011c09d00450b8617082e2841f05141074573802635e2022c08f00890176008805c803b003c00e41018026040202fc01100bd018600880608033003c00c423d801a08f211fc00d047d037600580dc808f0024023404980120122025c0090095006e007801a803f003c00f41038026040a2b6c5d70b9915ae2eb85888a8f175c2a3455b8bae16a2003c5d1000d13c62e884f08ab3177c6cb44c18bbe13022aac55b0aa915062ad85408a67156c29945218ab61482287c55b0a1d155e2d185948a97168c2c0452f8b4615d2291c5a30ad914362d1850c8a2f171c2df45118b8e16d2283c5c70ae5140e2e3856a8a03171c2d544c98bce132227dc5e70b7113e62f385b089eb15642d044e98b8a1672272c5c50b19138e2e28516898b178426244358b9e10d2264c5c90869001e2648006898b131400344c18982001a174c03700120ba2252c1f71a3d066622d81988337116c0cd43d589120f520f8c48d03e10cb6245832c87b312241ec432f89160cba198c48b06610cae245832a8733115c1cc42cb88b20b2a163c459058d0b0e22c82c28593116416443d789120f5a1e9c48907a5067622d819c832b116c0ca448788aa121a0fac48d03e907be24681ee8873116c67f4413824a0ff629e80818b8e14ba03fc081093e01fa1d8c3b100e201bc58043b1965201cc5bb420f8026025c0f0820f00b90d3e05980130a2e144c2e285e10a4e140c57042938a4a174427c821a84af03bc645425581de2fba10dc0970016069c6bd40238a4a148c2e885e109f21394023834f0045083e08181979ace141a0b8c215009904ce2ef850081ff27bc49240b7801e00bc08e8018808b00cc022404d809a122c24680b701fb027c03640b98912123440c40b7809a124c248848b091a2122026c04d1aea03f42a5815f017202dc225843f009e06dc07040b79aea29cc533809114da05145378031043e29bc05b8a75001a057c6ba8a6d09ea29a408b83ab1aa903f607f804d02662b0c07e8acd01e22a7a07ec04f01f904ce249848f1aea04d43ca40ff82e2078405c80fd009a35d4225843f091a013c0db820f01fe086c099819714bd086e2468ad914c6086c0d18820841f057c225843f036e0eac073419795a636242f9417181fa01346ba80b91566124c21c844b087e013c55a821b14b206dc0288d8b090e065c42681d10f3503f60268d750926123c24480b902e22b745618ab71b4603f41e28d45025e28bc50f8688836b278c259891e82e302e40268d750826013405c81b5041e07840b8420f9aea2acc55f8a83043e2a0c2498491010a1a6c51941b59b4601320b8c4910916123c244848d1a8a287c13986b50d72094c35940b994f2013205bc2910761013605b8a6b009a29bc0758a68816f02dc0268ac3155603ac54f40b7891602dc67680b882b7229c4a8820d109504ce244848d03c2167a05cc0b701720134225843f02662b1c5738ae50952013c0da8ad31b66086c4274133816e02e4026844b087e04cc30d860d155e013c0da8ad704360684252413385262ba205bc0b9009a369404b8011089610fc244848d016e00940998aad158e2b9c548800b043e00c40de8a5f1ad6069c410884f03c20ff41fa8abb1b0e05c2099c0b7004a013405c8133089610fc0de8da50912123407f815b15022a0c54b8a55034e095a0adc8bf012e004410f80311ad609546d78009004613a42e2855702b60f142f48aa682b7025c5588abf034e083a07fc489091a36c46be8d62816f013405c8da5012e) (q (ReplayFast.packedGroup 6 0xf6c303823b0b7a156c1c180d107212e36257860a971707dc0f74b8781a203d43598b178b4e14720d8c1b101c9050e22881b8819303240a14a31845e21da2acc55914622f7a34ac46d08c611a450b45198a32012a148c3a9052119f634a867d01a61a1a34ac0cf01a21a52208c33f04022c5a207c40f005210425bbc107025d01866c1806096e30a9415d4b6f8652019a5b5c08f006213425b2cd01047d2d8e00780151675156603a806f163d036e0078033011e006c01684dd09b214d4003855901b634f25afc22d05de333a269c4d30901006e03a802d00351416039803e89e313c4282425780ea095a5a5c35509ea13fa594c0fb19bd2c9e2c185410325134e26982ba9647064c58dca5d072d2c5e1f384a09613140c12745d3890213242e940018aca158c1d684e70002011a580c53d0a3e03d2574c44d08820b92573c3410b3d2b965728bdb00e62c9a572c07500de2c6a511c09514452b8e0698d6095c303541cb408383f6020a56fc381071d2b761518d2295b70fac2504ad988ee2b5e0ec848695a717843594acd82fa034c1c086b308de350a565c477090d2b2610086b881070ce40318082958f07dc2504ac586721282561ca511add2afe112824904790a461488242957b00d4039805e864f0c9c036425983f633920a1c14301b904ce19b825902652aee28b8592957313ec29b45dd8a821774240407d802e01f255bc22d156b0e0c1c7477b83aa1dea559c22b071d2ac60508848955f08b42e44085893a126c042425b84b609ca556c26b155714bc2d64aa989f60f1a03ec07d1a2e0afa553c0d102d2049a54fc3150b992a5e1c183910bc317842d74a95862e121a548cbb918b2069c64a4a8f81a20e5a545ccb7179a069463c4a87883e0a72541c0d1165d2a061868a3c94e70c642434a6f845e10d621a8a698a960aea533c3e30941298e5b78b6300e22be2530c0ad00ed290e521853e94bf0e4452ec5010a79296e0be818c860f0cec183859e94b30e0c1c84a55870603ec12983cc94a70af40c68a518a82160a51cc0d10d6528d651c8a3516e201cc5914a478a9a151251cca3917ad290e2a582bc948303040424a3d88ea121a51ccb6500ea2c5a51ac06f00e22bea518c073165528be23a8311090d28ae0ab80e2944700dc2684a1f814200aa4f7c42902f1249645f8925095e12cc4a74925943a12f44a948d1939212cc48548bf896a12b425c895089c30acc270487787060e52424c159005520c61ef83d4905300cc01b8aec9033054c10c44d18012134202ec09500ba360c02348078052038a3fac2db0f2b0a3c1234685811e1a14025477b83061cf60ff819483af11dc0eb84868d730d1404446b598da068c5d846b387020e42354c2a305da0af234dc4f90b491a2618c833f06f919be0ed81948c770cec250461b86760b0a306c2b3065917ce0ac82188bd30c4c2e645e787b612822f1c55b0b7917862a0818a8bbf19bc259863a8baf06642e8c44f0731173e2c9850704dd173619a82b1058517262bd85a7071e10bc15d45bf845e09ba192c351064907a610481e88b470abc163459f855e0b0a2cac1830331162627d852a8a5311f40db43f587ea0f2a28dc38907a51386031832c899f05cc01544cb83f2128203dc03b00f5108e2bb83b18a6604921afcd4d0a110ba608383d48527141c2c9427582fe07aa12ac015001e09b211dc0150026083a10dc011001e02c403c420f87060f320bac2a506450116004802d02ea01140cbc4cf09b105d603a801882cb0e2c1e94147867e0222099c35f05660caa098c3ed04e5046e00c81170169008e159833306b20caa010c3430941007e00f8023004230440168b408043051c00f811b009e322a00fc023028e007c58e802d0261007e00f8a450041040e2c8831e8043051c06480230042040c0998165006a083c5a8802d183105965bb802d160104ce0a380230042040c02785a3196603b4622410382060a4a01ec2a5063d008e0118be9028e007c01e816502a605d45da8b8b1682013c08a8095006e01cc608801909ba136426f859f0a6a04cc27180a9008e017c05a8349192100f600f8023028e323401e81659916046e0768c2a807b2fa404b8165037e2e2c5a0803500e6046c26d84ef1a92065c00c803d00ba08466b083fd0241046e27b811a832f136c2778019019e00f208dc21b1769008e0a3801f0236008c5cb8197011e04c65ee804f0261065e0a981430192004c005817502ee04540808d471afe09d40cb8bfb015200aa0cbc27f08462ff2098cbef01da2f82011c0230262050c06481968377133c528419782a605d41d881150b2904c60278153028603240ba811502021494294853509c204c45af82551719008e0dd81430192002c11d8b09006e054c0098175022a0404292853505d2067c1d881970046077c1088b5a8047149c26580370046017a11dc08d012a2e720ddc153009e2c240a180c91696095427b81751a8e0454080411b828e046c5fa8b97034e026c5b581430192004c00580331a7a13dc27e83ad098a35042f180dd04ea08ec1cd824317f1046e0a385890206050c08d8c45019206ec28d8b5e820701cc5c881430192078408185250a6a086c5af45a38192083c28d803516bd16260a38143052703245a881e102060a4c584434f87020e5210ec377018508460548210828f) (ReplayFast.packedGroup 6 0x1f2269ecd3d0e5931e663c87ca9a7b28e440a4d3982fa07040c54d3782fa070406a818a9a6709bc55583949a6308bc00b85709a472aac55a46eb8dd612cc3614d1f8456258a38bc47f17cd1b3e38b84b30d9d347606a822f155a28c236ec6dd09661b022f0c1c50bc228c268bc3330b51344e23f8be09a1b1e64258878299ff08b44ab457781a628c22b8c03b04de15c42bb857d0a1e0afc03d82a100b20cb2676c38507f60f1a672c72d09661c7a3f0c7e109661eda667c7c109662042659c01704dd326e196843b0941324606a8017024932362a081909917204425888029483018c52045818352160452d4c89807632166228b6f89722dba641c5ad0b5e15042a58c75032131e61fd87c298eb10cc15f4c6188c6247262bc4b30d0a220a5facbf50c9d311638d84b30da530ae47c84b3133d309606986b2983308bc6514c158512097a5fac1f9091a0cdc5fa4c11897e12c432144cb891a132a606c47907652ff61a8831e97f7156c43b42658502099210cc02704312fe618b82c297eb128422a8be897df2fac25984ad12512fae49584b913e507ae68a81ea97d30a5c5ed4be7903a12cc303481d921a12e44e44809903a2024257880c903b12c425d881c94032f9c25e84b9097e28025f3cbe7096e12d44994be7929e12ec49a4be19a9612cc6ad4bdb97b62f7625b84b9095a24da5edcbb9096612fc5024bb992a612c449a4bb5976a14ae25c852a976b207c25987c8975f00940894b9d82b2029410b4b978a2e083a5c8c4b912912e3619e85a885bf11d416f4b8b8a9616b24acc30f05bd0bd617a82ff12b10bb617682ef0fe10f361c183cd156d2dde15281751a260aea5b7c4ad0da92d8e22a8924925b24b425984bf13f124b64a084b112592d6e25984b911a92d4645584b1113d2d062b985fb0966203213ac2750bc734746b043cd8bc60f32593cb27121a12bc4844b27896612f44e34b1d852e26de53d84b3097e26da53dc9010962243253bc8fd096626a2483c9c50966241a53ac239073d0f3e1c283fb079d29b62b685bd0799198e53684bd097e198a536ca6d096212bc4994a6d92a212ec49b4a6b923a12c44884a03852e27fe2fd880d09661efa4b3c57d057d24c61168d088ffb12f425f88088fa31efc25d87c68d131a242598d648d131ff44a446778cee12cc4ff46778cee24c2342c1c114b519de258894c8ceb19d425784bd0f9519d640e84b30f8d19ce04f802a8cd32314259889e8cc7280c25989328cbf0024342465b85f20bec4b94659964e0b0232bc0b100ed19264868607895a242a2fec4ad128117ee25f85fa85db0be417687d08bf712c43e545f985f20bec17689668b870be417d87d88ae71f24295c4ad0f95046e016811a84af00b412b451b87c22dda282c0350a09096e19b825a89c30304344415382a6287a02ec03700b90c961538324828b05142b944a7814e2dba10ec33909c1028e051821c888f0044244848b002a29dc6838a75002629b46ba8a6b1b3a29ec223843f0c910f2e245848d00d50ec60c28b8a864f0f7428d426d814e0c9a12ac157021507b60f683db04da0f7433586070762003c00a801307c20f2c2fe41ed84da181c0088015001e004c12a852b0cae2d6c5a08b1d0bf2170c2fe85fb0aa2191c31381ed16a2129c33c45c3801e00541d883eb0b8517e632b800f002a181c59883e307ce17e232bc6070762099c327465585020982329c10d0052097a328c3710169193e140825e8c9b127424d8063065a114468245f981a6033c2fc452b8762005400780130a55191e008801304e90956136860707620054007801304aa14ae338852b07c619a406a81250a6214bc137822b0c8d095632682550bef004c00a800f1681095630383b104da17dc686864d04aa109c007801516622d8c0758b468c9b181c1d882670c970a2c12f4649873a0ecc2ef4255876217dc133825507dd17ee00780130102033c0924255802a004c2fd867704aa15bc27d83cd070a19161db85de8bf712b433c45f7802a003c1f583e70b8719ac11d85c10a5e09bc11586488a5719c41f385fa84db181c295826d095e19d2295c3dd07c2181c2e185770a6612bc29545c38c0e09541d84589895e12f4321452b801e004c2ff866d0837035409243cb81aa14ac092426d876209b400a8013079608ec1fa85ff07d619b21e5c3b104da16f42ad84af0bfe0fac33683830c9909b600a800f0026106c1e5826d0b81106e00780130b12106c0914589802a003c295c53104db14bc13643b1802a004c1d883dd07d60f8c1f486530caa17dc29583f50cb114ae00780130b8614cc2c443b18762003c009865107da0f941ef85f90cd619a4295858982d6048a295c015002614ac27d83f50cd90ec600780130c8a192c2c483e507be19c42fe823b01aa0ec42e145898c96003c00986550bee0f6c06a8653024a162411d464b87ce0fb432a46458c8a195c1f0864e8c8b192c007801301aa049429584fb047619141ef86468caf17dc1ef86568c97192c32d83e107be17da32dc64b0cae193e1f6864f0ca5195e2fd864f84760e0c2de855b0c9b034c1c8464b80220054007801301aa0494296852b0ab6344427d8391072e08ec217822d064612d425d864b07be19cc32d865f0bd2198a325c64d0c96193c2f486568c0f181c5c686088c0f0f9c2f883e30c0a)))) (q (q (ReplayFast.packedGroup 6 0x562406c929038221e23c2c1cd1251040e0818bda8eb708bc5188b8b16e119de6888a668ba705f40e285d28adb0f9412c442794a20afa1b0cb1d0a6d040e5fe892d0ada203469081031a7a06d44ff80d306c20d0c184436197f2198c33b89b7054a08bc12988770b4a344418f834703be08bc1298c4a82073484406856d08aa2ff40fd848d02060d0c25083ef1a7a19dc5fc81b506c227fc12981df15ae12cc3c2875b084d2b5e488893701a60d44629458d94ba21da213c169084e30ca081cd21101a15b40fd8d3d0cee26dc5fc81b5054a094c081818708ee15c41758ad682070e0c4ff81b50b1a12cc488884306a2040a2c6c58d126d19365c588768adb11545fe81fb091a12c425f864d068612842b683ef1a7a24ac47d867704a6348418484b1097e1d5c3e580d5125629ac1b0834903be314a2b6c64d068607ec246856c8c9b12fc258880d136e34f432644d789ae16924e8c8ef121e333c11782a30d1f1a3c518480d83f612341a2856d9a62198a081c56d020516364f187850706220c4e8880d01aa05f415384710b1a34e26a2c22d086934f619c806303f6021a2b6c17d08e215b2396c0d30e5934c61f285a89a3b03545708d0d824a33fe29985ae962f08b458b43f3870a11bc1f98ced81b20e821e3cabb078d2c5e58b8a6696ef035462b457184a608bc5b88b770afe016428b85711a0933961a182ca999f03443a44c7997160e5a36ec22f0db92ff65548bda97f323c4259898c95530eec3314a5382fa0a94529464d8cee193447d8aa911d10ec60138298840b08141d84b57851609822b0c4ef0ac12c766888320962f16442be8b708aef05f406785768be734142f981f0955b08a46844aa9854a094c17c8229057609ac541c5070afd299e1528320939f094c5bb49a1839e20f24b6c1cb03a61e6a4adc1c310c91e763ce89008b87170c3ec880b05f21faa2e1c95b0b860bfc3e7495b8faa0bf43f2479d85fe2362329c1d10bf3070c53342f58fd61ee40e4879c85e7194c2fc82f505e5194e4ad865312d9256e4d089b505ee256a4b6c96d05de273a179c9a705e62582534c1d30f95299e0e6884c941712f44214773807e1dcc05a499d88ae299a4c8c25304d523ae1a188ea92e3033c0c54309855e0c2416148f7854e2ff2475c31705952386505822f13391fa61f384ca8ea329743594265839a252a0efc26503be1d4419a82b117f11f864f084b113e5056668281f102b204323b2c44f03dd1c1e25f87068eb7033c3c2475991f6005c3ab475197d2193a375cb1701e5114e22a848d030e11dc22941f5830e07d236ec68f15691b3e1168ab70d1f29a42d6465389720bc448840db845e2dda005c00b01b519366cd89e28b9303841d945778386062a12cc48d04b115be50784b3127d128e11785c883bf077c13242df852e19520efc2df120e077c1f383e50c9a0b7c37584a303be0b7c128856f070615dc06a8653002e34cc115896309662362329c3e5130e12cc475457787ce1dc425987448adf0f8c4de84b31205128e0ef83e707ca193416f83e304a21c843ee87e90d1e1fb43f3801707061f3c115826f16ae15bc2518aa88ae303e410742df83be0f941f382510c9a0b7c36783e509361f142bb85711a6226742dec4b311ed15c61f283e30936264400b8571045225c22bbc3e70ea10b7e128865305be15dc68e81df07ce0f9432683e30b7a1c3c25986ca8b7b15dc32982df03be0f8c24d8251002e15c411485bd0d0f12cc47045bd83be126c32982df0aee094400b857104520f8c4ba457783be0f9c1f2864d0dba194c16f81df07ca0f8c2de868701aa15dc11684b307ca235a343c4b311e516f61f283e3132a035467f85778076320c43b42df83be0f9c1f2864d0ca60b7c2bb84ad09660f9c1dc87548aef077c32983e707ca193416f875707ce12e41dc879885bf0f9460a825105be16f41178251155a15da2dec3e507ce1d8c3b28ced0b7a156c55b875885bf0f941f183e70ec21e2c3438787007633b42de857d095a1e243ad82291a120b0415f877705d60a8416f4653963a194c0ef83e707ca193463c87e115061f2c2568d44950708bc2598699002e2a0a3f0c3e50fc131e61f18cce963b2c74329c1df07ce3392326c6530c992c760ef825118f20f8c3e087cb0f862c746764c7998f212cc40a4c7984a2077c63c83e307ce0e141e385bd0ab6333c2598d3c98f331e41f283e3199e1f8411780d102d2109c6174a438546290a67cc17d08de132264dc0d90472317a58ec5bd0ab628e253ac511070a0fec53a41df83be2c743274c5782fa062a0efc64f052e077c1dd8bda97eb290c52d41df8c9e0cdc0ef8bf5052e1cfe62b873f0d91315e25984bf0e112fd624681fb00c6326a0efc64f03be2fd2530c50d14c12fd614b8676940711f417141df97ea193c50183371a96354c6868c5703be035414b803b19f206440be884f0962210a62bc4b3097e351c06a8297097e12cc01d8d5518ad34361c1803b1aae077c06a8be908ee343414b8cf98a7a140443b822d19f2356e25888de9a1b064c0c881bf0866121c17582bd17160e4267cc53d0a0221dc11688e883bf12340ef8d0d0b5233e425882970e95343614b8d0c9aaf12cc25f8d47052e03540e681931aab14f42808877045a25ba6a9c2971259352e23f8be89a8f0a5c3c24d458772) (ReplayFast.packedGroup 6 0x140c66d42c583a21eda108c3b5042207fc1f1845717b61a3c225819a84232f6c14b82c508ae0f8c5ed8d670bba25b469588db042134ae162845707c62f6c6b385dd05d625b4697810b1a5534be162845707c62f6c6b384051a550b162ee84ad1a5e12e416285e09a5f12b42ee84b912c9236e22b83e31ace0bac202810b8182115c1f18d671a5e042a090c0fb024115c62b882f105fa236a306c3590c1934be1be832900fd17761da8bdb1a5e115c1f18bdb1ace358c6b485dd0423254c3cc881f11aa101c0b480cf042135a65ed8d69028f07fc06081469ad32f6c6b1845707c6359c2568d2b9a562f845da84b3128a22a41c283fb157303ec52c8ab9079134be0ff83e308ae34bc3474d67891a07ec3474a77847227722eec4b9128e29dc23085dc9acb0e241cc4d638712355e1f183989a8b242c473822911f134de20183d49a6312a461b4369850a0da253bc7cb0eae033c53b410f829e043a691c14f02aa0f52690c0fb03c91016202825d0215347e0b480f6880b1014140832699c30a0412e410b864e0f8c1c4810a99bf00cc0234c33889a0e625c8c3150595204e0e6881296ab23e449488e70f9222a44a2890b045205fc23382a508692b5e1478242912f22541148896880f101c3cc498991aa081c44948ef87c6115c24681fb1311234647788d0904708244114a778f9635844554275819e09d23fcc7f9102f073448d426584ca205a537c1d303a21eea534c1d103a61ee2079c0cf01e529660678d60880f286c07d88d482170f64203810a8f071d743c182f90edd2906142829891a322a4106884c8f4f233c1fd88ca8ee31e9c3b840bd91a207440e68952810f022404380bd00d926962e181cd05f5268612182e6931312844b6c33f17b51fae3f5890a904f11f40dc479d8412082c41342fb85f6239c48582f912690bee3ce82fd05f6237a4b2c95312bf23a417e890c91fb2264106883c8fd707343f548ef8416082441a48e590ce22dc66f890c91b30cfc2d448d787c2122425048d194d2207a405c06d00fd1fde0bf817d10551f5e06c8d0a8fa7224410388d28f4f07340e889348ee3202c0e987be8eb707344a7464d88c2275a2fcc64d0bf11d0e1f0810707aa0f64146825c8e5f0f8410084890d1d17e62fc87a9038e1f22347c33f094119360e8896c8bc323a417b891c8ba7268423f81c505e916362c682fd05e225922c6c95f05ee26922b8c8d905ee23f22b6c56d096612bc3a9456d8f2e12f43ab410382060cfc0fd868f011112d658d818a887b0e0c55943ef896a2e4210ec4b3103d02160428103067e0b2c18a810281ff1754240408581fe11fc5f0821d030e061421e817b01fe0e0c2c684b9117e15b404285710ba60a941f7872f107603543ad45d38e92210447780d50bc115c63de879b0f6e0a942328a6e810b1234081833f087a07ec04284a0843b03fc23f8be101fe12e410e80ff0b1a2b5c08181fb052e11fc2568bef0ae223ea2c6c71701fd0fbe1c185d2843b22fc07fc0ff043a0fbc2468103067e10f40fd84a10ada061c0c2808511a22ed42c68bef1a5a035432685ab845e30aa2c6c793133627b4446894b045e1e9a1f7c0ff124a087610e810303f60cfc24685a907de10f42d540858206018c0608084843b10f42b687710d12040c10e843d0ada0614222817b164e19d42c682a50e851dc63b8843d0ada1a223d3cd3714a22dc23b8c43d020615b40c38185088a05ec3b887d70fa60a943d387438fee1d0c6ab84b30f2d1fde15280d50c9a08b46ab87ef92fe12cc47247d38fa616362c68d470e85163606a87ef045a16340df8a728fdf25ac25988dc8faf07ec19f8a408f4f0a941c187ef0fee1f5c3d384711a891fbe25e86cf0f691f4e1c187ef0f3e1f4c15184711a862ada3b8c43d0ada2c9a07fc8d713122f8452c88d701fe2624081821d03f61dc45f78571096623e252cc0ff11ae2624081821d138626144d6825312c227461158d2304d508761ac821c9313040c19f81fb091a16a41f784550b55245e2808396920f2604476c4b311cd19363268b708e871d243a182a50d9d23865aa8c4c91af040c0fd80c10d711a3e060810281ff34c407f868e8ee327cc2b8899e8d1f07ec5f38ad717de2f842b88c2a8b7b1f7411587ce81ff040c6af805900c61a3c07f890711ae1dc41528351064216442be8b71045e16f246bc2a511c230ca3b8c4b3122d1a3e6af806303f63484347877114ee15c447689888ee3357c02c81fb054e1dc41a889d10ae20c842c8857d16e208b425988d693a30d4415383210b2212cc2ad87450f72035452c4771854e357c02c81fb0ee215c436789568d1f1a3c67089ca8d1f27444c5877f135e200411782a301aa1a3a476c4b311d93386259890e93a3338425989d099c312cc47f47718ee2261c0688ce10b22156c68f88769abf07ec0ac4d319a6235560818d53852e2492698c48d03f6040c19f8d310d12354c24681fb02060cfc6988d55054a355c6af84b30d9e23926afc6cf12fd355e25e84af0d9e23a26aac48d03f6040c19f8d31164d354e24681fb02060cfc6988ad7199f333c6a3c4b31a7b12f44f84ccf9256314e2578926989728e467f8aa698670aec2bc8d1106420d1c2704bfd845a2a3a4d3c2a5054e269a55dcabb19c116362c6818a8ba711942e9443388660c8256bc1fb00c6)) (q (ReplayFast.packedGroup 6 0x69e06e814115e5052e1668aeb011e03b657e80dd15e22bfc0758aa115ee159452283ad1b3a2bea06ecaf101d62bdc57580ed15f2013c577808f018a0a44583814b148a33ac6748afb07360b340d3851901b905061d78807048504f609c813d02822bcc6d08b0680932bc402780f115f100165728aeb000a2bdc0278af915562bcc0288b0304fa2bf455f8565075a01240cf81a315f6057407040498096026c04e8afb160a05742ba400595ca09f457e805116062afc2b28567075a35040278af9111e2bcc0a5839d034a03740028048911f2c040cf888e9603012c045809d1aa20a145824ae595d60b540288b02955703ac5784aa1873a089413e823e94c72c5453148a3914623341038888951b221c4a08207119120b64168845041a2282416c20b041220b2417c8a304160824417473d91a21cf2545c843041a227a0f9c1f903e52a1648586d300761f2218fc2a7063d29fe0df8bb3151507ce0f980a503dd28ee05f837c94530824105882a9047082c41148b790ce22dc103890c917322e4438820712391f6e3ed84b30f6925be51488e9097e25ba514c4b31ab528860ec81b28ab307542ca42d9869a0b621e3c55916d10c7e12983c7063d27de1f68ce684e3005c13849b195ca2c824adc0710169063e580818e902f0f9c2d448038da212bc36a47e787d60e623c0c12719fe0e52023c033013a011a392c4ad123916f60e88816807f00fc22a8bda807f00fc22a845917cd00fe2de803f0182115464445d381a61c3a2dec45b08aa2ed229cc80301a21c92277c0d3019e1e02253c27115560e5a21dc431031510de0698d4e823b14e42a2403f807e0ae454682b9092e115c24c8455092a116c1e1808908522a842538a3a80df01d433e403f85d6115c21b845508760474277803f05ca0f0c1df83af14fe10a40758a84807f01bc01f811c89df115c22c845b1346034c3f144a780ea129a01fc499092e022422b84550786125422d803f144201d421484a7826e19f201fc5d308aa11640198d4509ee13bc01f80b105f5047653e8a570066351427b84ef145a01d401f406f86da01bc53e8a2d005a01d43b98a5680df0bac24b837d08ae115408e806f08520f0a037c49708ae126422c849508b6022409b867d00de01d425380a7147609cc03385bd06b2034c4d1411d88ae126422a8459092a2a341e18429052e28a454281370b7a047406987688ba7115c22c845b1362034c3f244e587020c166a1838e8603139418084b706090bd62e9895b05e91e0e05f835d06f9196e25c85708b7b115c22c845b0b7a1f9a2e1c45b08aa11642e184570f0603544dd865b13ed11ee25989dc837b11ec0de4ced88de33b269bc86d01e52f660be846f01b2070c4b883a117ab13e429b402188b208040104b7981a6070c0be8a9685b70b6c67e4b75856609720d4c0d9030206a23b9c033011e1dca26bc2a5070608bc1c7825309ad161665182a30b090796106818103c92c961c58d36962b2c9458a807317a92dce1a182c882cb100c0b24b2580ea2c52451c947114608344234a6588de03646ba42478506091a512c341059501be0378a6500ea2892037c07300de28a258ccb1900e601bc5924b19963201d45ec4b2196422bfa5b4cb0316da01c45bc4b6796ce01c45b94b2196ea01c45b44b15964201bc58a471d819e03444074117822e1e8c0678734822f034c068871c817700b403a801b022e02ea6d1c037008d36861d580e29b3f0c6c0334b9581222e526cec1a70095366e0c081e69b33029c0324b11802600445884d9784020f8446c4d95853a0a7c14082729b27071c0e187be9afb1a8c06c870282af055c07042a987ba35f2003c535000e0aa466f4d9182be039a6c7c03b14b536360fb819a9a2b34541904d8b9b16070c0e6884e9b171f2c0e387aa9b13027c69d4d87813e01926c2c09d05a6337a6c1c27b157d35fe1ba8a409afb0e241ea45698af615a265ac1a719691aa652d8a510d5135ee1038d6c9767068c0d08bb29af331a416b8c6e899305fc264469b8d360e8a6bac181040e06a23b2c2e9020e1d92174c3e105d135ce0fe818303aa065269bc3db1a6d35c60ff819c9ad70fb41cc451b83f2146a12dc3df04b51836199860c9ad311dc0ec8a72800300240004d45811e337a511c011144534be2d383969a5700ec6b74cdb83fa12824c4cd0f1add1e7e18a861a84ab0f5412a83b2839f262442781c50f9507260e481cf0f7914a650184510a51073e0e288408393073c0e4879e96ab224c4a981c1103d26964ee898105de272246dc8db121526260e481cf0f55174e2e982f491df0c3c574480b854a0afa026c26300991cf64c489528143028403f469584c20132085c10b040223bc1f18135026e0e640b983890225193634a864c8bbb04d409b81730225042e085896d07c6115c5ed8d670423030418a837d00fe09b4161410b876a08440df810b17b607fc1f184570d1e112c39e410b842225b41f18457017a042c17589a51ace17743f580c106fa202c25988db91ce0bbc48d480b81820d641ae880a8bbb29a417e826583a607443da410b97b60a5c22b83e317b6359c10880bd12da042c32784050fd6099425989450bba0e140118b54880b12b405e410b88ae0f8c6b38405095a1fac085830f096617723efc1cd0fbd177647389451a8a246c68485038afe) (q (ReplayFast.packedGroup 6 0x22c0228a3d17e217e4187805701460b9c294828302a5022e00f81f90266080402e8069061e2fb404580f117c5022e0fc813304020174034830f003e2fc4022c1f90266080402e8069061e007c0458b99033e04540278bdf16da011458f408b861e07e4099820100ba01a400f836d04262fdc0458bf1022a013c5cc8bdf01362c7c1e3811a811706fc51e81fd03f204cc10080690bf22fc202ec30f0479007e00f830f093e017451d836d02660b341738cfb0506031c0458a7102e604c414d408b995632a409f8bbe803f0c3c24f805d14760df402c836d02660b340fc80b705ce33ec0458283018e33545e88ab10132289c64784fd09fe350427a8213033e085c0ae81611902007c2da8cd701920fec1ab408b859a022c5e98099063a04a42cd8d4916c22af4585408b859a0b9c1418ab1028a025451384ff09ea04a409d82790116336209dc13b144600bc5ae414599262edc09fc099063a09dc5a58a26816f0c3c24f805d14760db409982cd016e333404c8bcb05ce33ec51380c709fe332c27a8129863a09dc1aa40b7861e127c02e837d02660b340fe80b7005e04a451e8529028a078409f8a2304ee17e466041e1978a2f4c18e81c8828b04a4017813f061e28f424f805d147604cc16681fd05ce33ec0638cbf17a2073c0e48a2306a63352063c49d018d04a6187849f00ba013c1be40c79a76341c08283d5081a33aa05bc04f147a14a42fc8b4c80e309fc21986d480bb017418782cd018e01c41d680b6818f0c3c02e82cd0a2a14d405bca27161501c6187805d1616149c02e837706ba0c3c1b6809500e201640fc811516560f1c05a8031169204a45a18145154a2d4a038c09500b20db459583c7016a00c45a481291686031c599405d86da08040fc811500ba01c4046811a80bb0ddc1ad835d061e0b342f384c30426306c1bb8059078e2e7c513805d09ee078460284db182602dc3c145e7861e01641e38c848a1312b44684433841a1a7203bc0770a16142429d8d1108660632099c133061e0b84099c13317b50c363e789c8803b00b400e42c1840e366a13fc209040e1aba099c13308ea0acc1ac830d05c504ce24f81f903fa08040998309136e198c4ff873f15d600ec4b785e7145e06fc6b7853d0a7e14042a5898d05820afc17c842f07762fe413f892c931b25bc11488f1096223ea2f3c4b3097e26342f389fd837e28ba2f3c03b0cc635bc29e83bb0772140449685e713f923c6478822911bd2bb635f82f90d912bae5a884b3097e23120dbc44f036d04ce188813307720b84331424382fe0612099c13308ea0acc12182e485c3008c1ac82e095cb06fc51e4adb897e24e2170c2b305c12a36114813c905b20b45464ac3841235b2555c42106612a86232845f10e1256e046895a94cb071c5324085871a021254bc1fd033529e62448d96948b0b446c1464d88fe19320b2c3db02c920360078b108fff0cec5c845dd87ce1772108c33f0421193622f864c8393072440687fe89e32af4278850492b700b44ad4a27812a368a0a1c4430285039e0ae80e688e311c411c838101b20e8a50fc46f0351223e11685849053080440b482787da132a403c38119d9022e143808a855f0abc30d463b88b218ea160c03b05811f3e01d807683230e4452e81908f9b27cc02d871a839f073c5aa47839b560ddc60b465f921a00ec36a419182fe064232cc751032506de0db81b902ba038a2f3c38104fd17461ef82588b3f0f746b2459d8302172a2b3c23305c9146662f824918b913a606a843b8b4e349421d83908987076451744b582fe12d21d5c3ab1b211086032806b014e0caa20ac7cd045e1f3a1fec03b0cb10f96103820d11d10f6624d849f0ba2066a1d7c79d107d0d8e069823f03250a3e1f28ce2851b12242f3427f845e0e3a120c451089a066c24e8398847f29741c9423d893e1e0a0c1c18303aa209a0d3c2eb05fa186c4d7418581a62a5a0afc44308a206da0a7c45715b5052e185859e827b00ec56182c081bb047c1fe818a8143116c66d408b82c2287a025c0a5014101262078415051a0f62002c1851b19000e0a78176800300040248af68003069c09e804b02962c1c575800515de022c582827f011e2bfc16b800115fa2a841128af3047e0e6c06e80028297108457b814b02be36820aac29b067a0a720a5caab15e503b6142837506c503760cf80e4809301240488b0714f22bcc07680dd15fd03b60028aef01162c140498aeb05ae03b2048c155144d022e142809116060dd414e842915e22bdc078808a81230a140a58aff000a2bbc024823d15ee00ac6a8859d02aa2bcc57d8b0701222bac16a80ec847b0a140a58aff00922bf41128249005604f40028aef00622bc4575808f05aa08f413e8b0702be03ac579423d800208f20a5cad702960ebc579414b851e09040a58291160d052e002814b15dd022e02a8af8809301245798af1004a03ac045404b80620014577404995d6012401280e08093130c1d583af160e2bfc13e819f000a2bbc012804915f6012c018808a89870094071414d85a2360c1ab84e90ac9022e5388af68097022c0a6827d00060b5c58280a715da20a400884c28007000432f801300062bd411f839b145501260ae800515de023c2ba8afd160a089407182d707362d940254005834e2bfc0028b0700922bdc210c1550841) (ReplayFast.packedGroup 6 0x127c184801d0d6e22cc460803b09861fdc41589fd031a14dc2a187d71189007600e86e10e060a940bf84c30d4611bc53285450b960e0438083bb0261007602d801d1366130c43081cf1af5007602d82cd054a00ec4fe81451a5602bc29b853f1a223534286854b02ea0c84561807b057e09dc134801d06ae166426c405d818e04a400f8133040207e424f849d00ba227c48f86c9126a016c1848901027e27f4695413f80760a9429b853f1a22152c0ba82bf04a209cc478405d826608040638173025207e424f805d12521b1c491889d061223fc01d813f12420e040698190827f0174099812912520eec0ae405d837a017424f8309003e26da02ec0c70252007c10081fd03f2045409f873f093e00ec68d85790b063444287814300ba33da0a1c05b1a4e0dc4533413f818e007c10081f905d60be409f8a3d037e2bb444a805b028a34ac1b786770a6d04fe15a801f05f50176261831115ca1ac402e813f14a2346a063c01f03fa031c3e881fd018e007c3fe40c7803e04cc0fe820103f2031c0af8143097e1a4a0a1c1fd040207e409980c702be007c0a184bf0f5d050e0fe820103f204cc063815f003e016c0a1415f8f7a1a3402d87ac818f031c0b9801f026607f40fc81c903ce08740af87bc843b12fc0f3c7bf0f5e201426187a103c30b040e7ca4714c90726063801f026607f40fc849f07760c2464581cf0f7e1ebc0e487fa839f12fc3de87b50f720be458b41c98fca0a9419085970aaa0b0426187a080d3029c034417382e606f600f8bda835f2b0c32b8a048353052c4da4173803e0ee4331415f86961f2a0aec4bb124d050e25f87fa826312f43824129803e2f7206fc823115d031e00f81fd168101de61e8c9d01d631b202ec6b10f5a00ec0a58898803f08040fe805d003e01dc25c8307176a12cc4e4803b0e3501de03b805d018e081c0c0801f026608040fe80df043a07040c685371a9a04a46cd40df89720172063c1f9003e031a03bc05d01be007c25984b91125007e06f805d003e0bac099820103fa07e424f8173028620dc54081bf10f61abc3d5805b026235bc03b853f14c20df2098c307026101de1a387ab02fe1abc43d805b150206fc6b780770a6e353411081e6828705cc02e8133040207f40a1820702ba1a64400805b1b36153c2a38a65102a0ee433a415d840e2a040df815f07720eec0ae854514ca1c4c4f58a0700b610da0aec2071a4a05742e98d3882bf057c0d3c4bd0e31057e1038a81037e05742a28a651a8e016c6bd8d4f0a9e034c29d8d2b060e26f41db89c082bb0604692854d031a366c02d830703c1050e0b98a8100ba07f40fc87b302860eec0d44143919206fc0698d390a7a147c0a188cd077206a20a1c0d901e9037e0b9830701be007c175849f06fa02b40e481cf077204cc0fe815d00ba080405e84b90f9a272438d8143103d037e00f82eb0392073c14b829508fa04cc1ae837700ae09740b28149034e037c20481af02be23bc1d941a7868e0a5c14a83b90292133c06f8409037a058c22880f9076a08f40d389c91436267c4f98a0f04a60f3211ec96312d625d44ab84d712f9069e17e81a7130e26f44e2825313a1073e23e801f05d633ac17382e508a2130c0e783be83c326bc01d880082a3038c51581510259073e1ad815f11de1f9a0e4c4c312490576261815c835312f44694173896601720afc49909260b741d3415d83f2031e5ad805c816f2b5c574405d803e0bac157805c8147028c3e5408b928212bc49e405d803e0bac045805d016e0b9c67583b9164d02de5f3805d83f207f41008133003e022c0ae82eb093e0df4056849d00ba02dc54084c3037e0b9c67d80c719d60a441dc83b707a619d44018145114222945bc8820828b016c0a1cd2b1a1e1f3a05bc05d03f207f41008133003e022c0ae82eb093e0df40568115016e0b9c14181431406051467b87c9150a00ac693813b0a1606fc29d8d2a828b0bf444a87b500b600ec0e889890f9d050e05b814505fa22543da8839028623a20a2c14512a50576175849f06fa057449482fd11b905760278a80814712bc3e3408b803e022c26189650116130c0998bef0116130c05182a517cd028e04584c317ce028c04584c3068e08040fe8c85095a249402d8a85052e0c8447388f90b2208a44b340b78da60bf435f40a38116130c051408b826607e41a3801f05d60b3410081fd022a057c04580b702ba1ac43d6889d113204fc01d82a50a7e152c15f84af114e0a5c44b415d86da05cc0ae879b108220f401d805b054a0d846b7415d88fe08340d488ff0c621ee4317830300b6162c0ae8d4f055a0aac06584c4835311ac10681c50f7a00ec6b785370a8606a425789230772249a0e2c05b054a05720b9c68d0d8612bc368829707761afc36086cb0452058606984b4816f08040518c850c0e02dc5f740a3822a12b467b408b837e28f40e482f50116028c05bc2a500b60c842cb85551ab202da0afc84f0daa22ac3e5892b121a197c152805b0642164429d8a5b037e28f40e7415d9a2a366a0a2ccf70da61f24494890b109a050e02d87cf06be356209fc8211b1e1eb209dc15f02ba050a098c7ab0d5e00ec433412989661f32064c84f016f12b442640a38d3a1a340e286d2811720843d681c519ed01160388db4803f07e4099820100ba01a418781fd003e))))) (q (q (q (ReplayFast.packedGroup 6 0x73e5ed83bf0482167c131849301ca1d1c0e7868a848309043cf430b8616168a2dac0d1127d129e47c894b04a624a20f5c01704a634ca0f0c46f01b21a6c51c41cf839e1bf436d86f70d761c443568715134e094c23684a6839f1a2c3ac87390b6a06040f08b29039e07aa2dac85310b621bc43c888d04520bbc2da41e193da07845084739919620d445e88b1119e0364129801716751a2e39c878f0e821a2c0f0877c8eb326b443289bf03c222d2253c385094d1d4625e8a0c8e1b1bbc259823912351b1e53b898087271b1c1c941eb83d6232a262c9931412231c386888513ca1e2426289d283d71c444ea89e9132e07ac3c7400196322d9c00047478eaa1b4c42688f9123622a449484c51295178625684b90bc1139611784e48e5b0c1c5f346fb8df628a454541ef804a04340f7420b8412082c41941ef83de02946824709946a1cfa383c4af097a23a2139c49f093a09cc0388d3a89ff13fc14e409b808a037c1d7809b0ba5086601482188e0b1e9c46a46b193861ac445a46fb918a24dc1038882875f22e41d7820d0f3a226a37ac9450966285a377c4ad11d91b2611588628d8f1b1c36489ba8adf13d42b746e1990a12cc3aa801711f11b7e39e82fd0daf22dc47e820904162092364c229045a264a363c22b045a261235fc6bf13811b0e25e84b312fd1b06257884a89df122c27746bf896226ca1eac22b045a1d7a12ac40304a90eae0ab83ab0551012602483d48c0f181c42c46b58d6a1afc65a8bc48d7f06940d08bca8d6b1ad463b458d8b1a27644e182ef12f51af616b8cbc8d6f13e42bc46b181f61dba34cc2a313b51a4e1168c791261174628e80f6826308a40984493892616aa269c42f057d124e68988bf1a9612e42498bdd061e1744183846508fe12b45f38bef11f60a942dd88e905fa08a4269466585fa03fa2e8c33306b217422ecc48b1589124e25c84928ae31b7c37282390dad124e45f84ad0b7612b43478bdd0d2615c42328481123a119423f8be7076a102c14b85d50af62ab42ec85110cca23d4218849285e30bc438b46938d261a5e25685ba8d2713d434784ad08ca1c5c34985d509020bc6178891c8d27169c55b840a8d1f1ffc5ee430587060c12332c57b0546172c1c288e3155a23d22f6c10b140110b60698c568317062c21684808a53199410d85ec86c305a43bc42af82d61d1a001c36100060aba249c0d904720e8a248c0d90f85123e245833306a90e1e06980d10e3d0d1625688fa826b116c29440b7870e02da081c345020502e6249848f026e02e409a403989261244246848b010d001e01c8006829b09ec0a6468d895a149a33bc3e70c7518be1da89248c0f08b442b45fd8bfa25a417889628bfb0bdc17e89a88bcf19c411d866a8bc7016403c432f99461bd20efc1df065d174e41788a28ba30acc1958c1505cd16ee0e981cb109d16d602d89ce85b30a8c16c45ab8972166e256884e894f06042534599950609ba2c5c5370a86342a2b4c3331555151e0fc83e7025d053e100814e8a730fac09b452983fe1a3a293c4b90eb22dba061c3b1018513fe01380c2810b123404244fd862a339227ac4b90bf913be19984a089b311fc202425f84be361c19744d783f21d92267c5e30b8d1036483840b895a12e447443ed867a0fb21f2c40b081a00aa06fc0df1072037c1f2889481bf037c103882310a913160c081eb81f607aa253c0fb14d90c8e0be8ad283d7094c153805b03d60c8a251cabb14a9118e0fe819c886f2fec2a742af84020aba21ac0d1147205a42d7852119b910ce2dd85b2810b0cfc0fd8411051a0212204cb1d0b490fb61f680a08207209c2e881028243048451843cd88b607fc14643ad80ca0cba07fc4a301fd078602d81e084ab0e2c12a43a79ad220e2157c3ed0269048609085ae83c70e0c12982a5045e0abc60c84350afe078c5cb40db84a2036a1c9c9610b5625ca1b8c3e107a90dbe199828c831b31d40c6428385062f321b0c20107da04da1afcbc1194e0b54656435b87860ef4239848686af30ec60f839d18810d561f380a086a70a0c5e5431d8562019a181c22b002e129a17dcc2d090a30d217ac05105950b8e277853885bb1bec37783510e110486299812085a30a245ba8cfc856b07e40f742af84a6036a156c91b12a60d4449442ab88c62a82148c20d114d0a0e14182d705a63312141ccc705aa333213fc27f038e072c48d427f90de074c41f4279923a12bc48c42778d2e09760e686d2847b1d6c40d42218fbe23e210ec009001a2ef20f3c94f095e254a0e4cd8102ed06f60ec84771529026e11c89b0812f025c04a808f01362f5a04bc1bd011a025c5cd41bd972a2e4a0d7c955130608b44c741a990a221fc11c886880e3009c14e4045808a01c435e41918702034c1c940b7816e33ea0b9c0d10e59057e15982e282bb260417789dc828b21b407b414385a20b4c5e4413381a61d4400f413185de3424094c5690495031e05783811a8502be1c08ab280bb0804622401f839a2b8a00ec201003e04a402e801d0e0e007c0948133003a017406381fd03f202bc4618771026104fe17580568263127c0d489e100b600ec69585370a7e353428681ae815f12fc02e401d80ba12fc099801f0402127c0fc8173061201740638115003a277c45d86fb1356073469585370a8629942618872803b) (ReplayFast.packedGroup 6 0x50e0a18352882f00b4328430d8e360c3440f440b88161c74069872a88171c743c444098d861fbc25788e8880b0e246b543f388e60ef21e3c0d9038215dc0b48d36875705ac06c8d370aed0e1e44884bd109d0d8605b85f8869f25dc4c083fb12f50c0e1c387c1019e1d3217ac92f055f12c44a342a789662132141c0d5069d09de1f98bd514b509962fe89a484bb31fc0758c50847b08f40b7816b0e8908f63b681691211050e0a1828283df08f4157891882ef00a40bb415983de019c0ac423d82de0d82110c2451971074e473890b11f21b4c48d8755094e102205bc2a7016d07460df8198816f09741818d6903a202dc1da823c816f09dc12e83031ad207441f580b7047a0c0c6b481d3080a09941e383ab04720a5c0988220847b0c0c6b4823d095e02f2132c303037e0c5417a805683a30744132440594de1fe21e3ca690fd50eae20b8813128908f6202823c800300041e3824913610d2e1a5840a84ef136413b8433060635a41d54409955a08a4251427788660c0c6b4862f086606fc13b847d036e355c356830284ef0c0c6b487f904ee10240df8595124a074c14b82210b7a1fac1148aad150609c22dec31500ad16561818d690ff202f40568925052e0bd43f582a3096601f217ac37905e910ce181825d1ad2099203ec8e70eaa2a1436988f9045201f2132c80f039a24fa0e9c2650fb207344734049871201220e8c1d303a21f021e4c43307910c0e1818bda88131c4439543039552097449642e38e1e204401d89bc84bb0974153c1bf0b2909761718bb50ba60b8c12e873909fa1fac06080bd01a60b8c0df86ef0d2616f4187805684bb0b8c2e980bd09661bbc069875905c6174c05e84b301a61bbc181874707ce1ce412e845906760c5426588a9052e088418385cd045616f43c2839706a2016c153840886071d1c2e982e30e22034c181825c8eb32f9c542822d19060e5a181c2e3017a1bbc39c8297060608823a3c2e312491ce61718bda8e2307343aa42e39ad20b8c6b98477037e06f433183b9090e130c17587110e721d1c3ea81cd11bd1d1e11687470fe22014281c50312611d1e11681cd125e24443a0c191171624c2388c96f0e8e27fc26181cd0e821c423a3c1bd136d1d0606986928e731f940e689008dfb034c3944129825224c2171c1bf0b2a0b8c0de84c30dfa25bc25f89b70d261c46258891c8dfb1bf40e687d50fe21a4c3f246fd91be240434989108ddb12ec3a942e3871a0e1c25f82e28367038c0d946e1845a1f7236fc5a70d65161611685848d9f0a8c17786ce88f711ec48d458585f2119c11c834d0b091aee4a184bf13f51a364cf822f139106be1c681af045e1a32356cd6912491a6e3638a168ba711fc2e9869797d22492332c45f18c10f961f288308ba713643bd814a882f074c2e94027804a009c20b465f9a9611fc1c683c28c7722fc23f8bdb0b370a5c0a5440b869a1bb20e7c22d039d052e155814b09e90c7e1a8831e829712b4205814b0ab211fc05e440b881612e41a24527802e2a9a205c40b0ab2052a205c59b08fe12b431d84590a5612e44928bdb16de0cec3f487570a4e102c5708d1d0b5a03e4297879f153e32cc2268bef04a204641298be08c7712b423f852b09722f9c32f822f01a62c8a2cdc4b9095a1f2c06984ad1156102c25a414b8d2e12e41a284b90b36052c069842d0a7a14041cb840b8456102a0a5c47f095a166c23287cb124a2f6c474849307b612240a581fd0c761994486414b88fe00140a5468d845625720f0c38103c110b60e1842c8a73070421642c583fa14e2003c009000d0886162822082ff0e1418f411d82fe047450f468b964a0efa32dca5d15c10c8e117839685e3034c19142ab85e20aaa326c0cf1859174e0e887c2858b074c16245b59866186a155c47f124a11fc5ed82ab0b570f8c1cc844d0f3d168e32f87ca880b12e40e887c6855711fc5ed847f124a095423f85690c9a196c20282aa8ad30f8c05bc0b707310aae24085d50af612b4155454980521522043c343010d02de18780b6898b03644e044278076109c6c744a3950632ca06fc3af01be08e42e943d9893e04da1ebcc3718ca03ac64a43ab82162492178c3b5117d09562ac8254855711fc20584b917ce23ec556891c84830c1c5ed41cf85fa2dc20a5c1cf029612e4256849309ea32142d5868d124a2f6c47d875707b60344183890d045e2a3c2d285ad0b5e13e429785331966049412880f907ae05941f88807128d052e25c84ad039e084c24985ab0d1a24945ed83b50756251c47480d9166e052c18786df1679052e1ec814a839f0aac12081cf0b461b8425141cf839e113c6ab892484830aac38d899f0f32005c17882410947084c39e8b2c85e30aac0e7844f12a612f46ab8a1c8557095426284ad055616ec27a8be709720bc425144c5839e11442b442558b3e124a0e7c1cf0332084c12a862f098a1cf42d183931885168e12084b30b6a1d52120c241141d13160df8493124a2c9407c840d055612b42fe84810baa15344728aaf09e9128e07f88fa84ab073c12a8a9f17b509560cd849d0b4618bc2b482a10886249412a84c50e8e32145f08bef185612cc5ad805b09461e622d1c19b093a124c2b48443124a095612a836502c915a63cf8bda848303443cc41cf877e2f6c0e7819b093a167c3278c330ad1)) (q (ReplayFast.packedGroup 6 0x21e100808682b311040db4153816e09fa0a6c0b71b1501f6230807c828b02dc2dd413f816e194a09ec31900ad04c6109804d8912122c026412f896620e2088c68712e9043e05b8d93108607343d0410d82ee0a6a085c0cf028a25c207ec03b136d03b6069816f01ee10ec28e40bf81a605a427485d0815308ac0698b1b085902760ed8a948123034c36f4069891a07ec2d4406792622e2c057405d867a209a013c0270666019c02e835909d501761dd8091076a1bd42d5805d0e1a1b1a02ec3bb052e01a40488d63004e0f8c1da86f5190a0ccc122848b015202fc247809d185603b402e8be081db1e642038953002e2cfc0b4810f168901761c2807d07f601741cf86b10b6615ec556847a817f0eec1da80910dea02a414b80691ac6009c22b8c8506660d8407687e9185601f405f8be7045211ec55682ef0afe29d409840ed86c230ac5f38bb5045234b4067847b05de0ff205fc9c30b1a1f1454688ce815302441dd890681230a5c15540698776042a02ec46707f602fa015cbe11856094c5f74027804e019c6ab844f0056066c0cc849f00aa0df2015c3bb004e355c220810b07c60ed4675844d12b21ffc2278429052e0aac37a80671ac600ac0df805506fa127c09b815900d601a407e8001012100ae1b082970556358c1f1826300ce00ac09b849f03f201742108a6280572ed40e98d2d02d21932013c3750776043414b8d630152019c1da80270ad21e54015834708520aac37a80ed08f60d7c08884b30d35044660e821f199104362b48da681db252c494891b02fe23e2015c429005501a6382806901da0fec4cd89ed0e2a1e4c02d8017019e2c32076c9f30e361e64203805b04e901a63e283fb103d00ae1f1837306ea0ed41dd82971ac6019c015810b01da01a4086835d048e0aac37a834f08f608e44d885b50121043601583b5021a1564072410d87e200ac1b98149052a0dac0c183e3076a0eec26980ed1ac6084c088816280570eec01581dd00ce0dd402b402b87c60dcc14a82971ac6115c01587e9021a0094089812c821b0dac00e84a7109204ba015c295005600942b4836a80570f8c14b83bb02160dcc14a8d6308ae00ac2ba80a7094e080c08681f4826323544e4813d103d03f6456897b0eba1f641c28ab880cf0eec1bc837b07c6019c07683b519d603f2084c1fd06a503f6033825506ee03f408481d505ce084c219410980ce0f8c2eb40fd80ce09541f1837901da156439e40ed891a027205fc38507920e7a03ec46708da2772033cd63052e193c06082ab06f20ddc1bd80bf015a115c076805900ce173407e8065065612cc3f482a100fa242a07ec81f12a6267c38d8981061a2724285803b045214ec2be8685031a02dc4494067818203b405f806681db358c14b82ab076a0304076837906ee0a5414b81df04bd03b61bb837b052a0a5c16f80ed13e6286c4cf82531342091c4ee869b19a633441698bce81db35dc1bb86f506f60e141fd84b31342252c494891b063e23e2066cd31187d024637486f70db6024409840b5860612cc0b9878b019e204204fc47908ea0efa04ec45b158d026605b82a71125024e05b84b1109d024637b82390db1023625e889080bf224c0e38952808f10e4109404185de04a201ac0d10e4500362628866801300d46038051175231b46338c1f166a2e040198009057200346358227002a09a4023823100be133427980d30081017e0068c6b044e09a45c082b9008e03341184047970200cc00482b9001a31ac11380150aba157c26084f30196010201ac00d18d6017c59a400d811a003402382db18dd00360488c07011a00d400640478122301c0498b3517020a040168cfd059a011c5d484f70376136c1b6809905310246028808d966a0234603809118d902366368b81016a319c15c8ce919d6023404e82cd1752027c5f2850509da289a04fcd070716027c6c483e5021203f205acc6718d231b45d482d51702092405a80ed18de2afc67a827d083e31c2076c2b90602159205acd851a02291204ecb8118da319c15c82891a0633f40af831b17020ca45d48be5012a13c2046c28919fa0d941708298808f2e0416680471751017e5c08075005a2ea4047805f04ce006c12b84df09c6171202fcba900be023c5c08c6704d2095c1b685b1148235e202fc08f170201d40168d45037613dc29a836d09b6145400d82671482105c63740359702026459a84dd09be14d4271808d17ca00d402f8cfc811b00b45c08075011a17144ad4035970200d4053832901da017e1668d45175100d66348b8118de024c02f400d98d20a0401a8d7f053231bc0068b34806b31a45f282811afe0a646378035166902665c0826700362cd2048c0ad027d0036140836d0132301c1bd809f0ce604e4006809d17510036636800f050200340178c590122054c6388c6509520534633400d84f600342738563148a319a04ccb81012600b403a80b50a2a14d402fcba905ae337a01acb8106da00d404c80730ac231b41bd8c0712b6144c6a4805f063633822b0cb81006a319c52285610b4117b62228a728b1705f42c58684837701d40dd8d448ba71bac51c45bd85de2b72001cac90b7a0eec00145bd818217b22cac48d175e34a226ccd23025d134e16283be894f0a3434a84a08947152c269447d99861af45e34433828611ea1a9c04f0339) (q (ReplayFast.packedGroup 6 0x279c4f580ad100202442d98048815b27ac06c819f03b624ac0e3819a809311c44e583110091019e03389f305fa0bfc17b89af13c60c1c4e5406785d624ac033887b038e01ec4f38049139602b44f883b913d611c406c85b3036e02443bf880103b6118a056c4bd125501264958049135e11d404e880101522b9c4c5407b92560eec69e406785d62b62024cbef015a351c068807b0efe01244b580b1131602cc4e583b900ce27aa059c1db150102c61f6844b152d02b65f7896b1a8e01ec11680ad18f224c418889ca815b0ee40eb89eb10f603640e3808183b6066a03dc80117de25ac116807b10f60ee426189eb0e82272a03dc42d0a7a14041dc819113d501b66a3892a809312fc4f14019801e023c0198d4509a213dc29a84db0a2a00640b380b2802b113408c40119a1a28c2007c00f09720042009c1070091004600784ad0c85003e03d80110c0601b430780150bea003c0098577019e104a03dc011182218dc09581db00f329cc222819880db00443218011025635a416d4011802a0aac007801302d2004403c8122802305d405880810256004406780ad01a20c041088604802305a403681750022003c009811f0a62143410d81c100f6037430987ff0c2101e60ba85310a1a0044007807883830704259860a838305d40b4800f0026047c298850d043601b409584bd03b607a40e084b30cf20ee411385de8383003c0e041e9801e071c0e0c6130c2e009c1dc82750c2901b625e806d025607a41dd80d1038107a6259867880db04ac036800f002607a40b4811f0a6214346b4852883d304ac007801307760ee42ef81c1070234341c841c1896619b206ec1c102fa003c0098169019e03720bac06d0bd612cc2f7401583d204ac0368011002a003c60881ed0cc217bc333823b0cba05d42cb850f00f6182c0fe81db0bda19ba11dcc1103da1ffc33341ed982207b4259863683db07b401384b30b1218fa0f6c1e9053608ec60882a7058212cc0088015001e18e415a81ec858304ac22a8011002a003c19285930a0e0b0446b833b096618e42df86308583004400a83250b2e15540fe81f90966180c323861c854f0f84095806d054e004400a84b30c5a2e340fc801d05be18cc2a98557064908ee0088015047617042ab82c102ea0c9425981ed825618c40f68632858307a414dc4b30c6908ee095801500260a6c11d83f5079e179c1dc85de8537009c14d863d097a19c214dc12b002a004c1e7864483db0cec18441e983d20a6c0f481ed0c16123c2c4867883db07a414d82c103d218a40fc8189025601b415381ed1a2d0b060f4806d0bde07a409582d1058217a433342c185a207a40958011001e199c32e82c10aa6143403d80790c1602b4180c1db02790b0609581e90c8600441608d690c310b460f484bf0c8507a660881e907c204ac22a806d054e004400784b30bd618dc19984cb0142187430186470aa6143403d85e90c6107a60f4823b896618f20f4c2d10b1208ec18081e918220c320f4c0110026189c0f4863e861b0044009830d03d218dc2478602861b18042478668860308ec16886470966187211dc589002a004c2a8851704760f3c2ef812b06020ee43354301876e04aa16fc06d054e187431686370c8e0fb430142d1896607e4095806d054e162431f881706660b42036c06d02571904259867a80db01b409542db896218da168cc110c6d04ae608812a856b05d411785ce85373044333412b8c6e0206259866680db020422a8a79056a27dc036880d0bee0b4432a85f680db01b400a800f040229e415a88d9166204ac5a380eb16760a6c678406d840229e415a88d902560044007806d16262c3416d8cf101d62c3a16dc20114f20ad414dc4a5053501b653c82b508aa27dc036806316ae1382036ca7900da0b4619484e080db2ebc03642b5801e004c2238595146502060078013010235745194081828e020430185f1001e084430284bd0c120ee413acc4b0bbd084601384bd0c11020618c829b001e004c0fd821104ea0b4404086210c3e188c17782b5076e18941168d1c810313841a3800f0026191c2a785510ad6020420d82db0c6618e431586310b7a191216dc1cd0c8e153c29d8a5884eb2a040df827505a317d4155c4b30bfd09d6008801304ea0aac30e42b583f6187c311800f0bbe091c11c8b58855712cc31442a78796111a14dc1ed11b1021e22682b10e86021a0c5c0b70902062c2158a5e852b292c52684a084070b3416e834d040506c632d8b7681d3023c0dd40e781d206c407382b485130e2c1d4836507a508c61c582d107a20eca01ac231006a1fca118c0d304610a0623784f919f20e8c150856683bb070c0ee427f93ae22244e0897905460bbc0e18bf484d31c4c01d89c081fb03f4381426385de04a6116812884bf1e8c01d86a484af1a2c1e1425589662452118c0cf0eed080e1a486fe81e3076c1db81790fde0c44078823104720364101891884630edc35d40f183b603c406c894302d208c2078c1db0012317c0788c228463071c64c422781b2066a10fc0d9036d080e0e3800883eb2c242bf40498712136402441df87e629ca0eec17d0b01074e1c0842d01a6297a0dbc16901a2174a0cdc0e50011060e01d817f81a6064c1b184a30a7d05de05b81c3107905ce0698d2e829f0cfc0a741638382162a0afc1c30755) (ReplayFast.packedGroup 6 0x1bc0a08ad104922b3a0a0c18b15822a740a081b581d600220d6c37519e501be0c5849708ae126424a845b026e06d402a804f035a2a8c51f806f152506d622a845b06c212540c58499026e125c22b845b15aa2a7414a8a3700a22a24037c08900dd06b602a8a4e832f0a1c543401b9a8a065c00d41a99546292422a8459035100fe177803e835300fc16682f2834b097c43141a3896603ba0b3c11108b2059c2e141a1895a05120cdc22d0221062e2148b6282ef115422d836082eb0144531411182ee05d4088818a80d30cfc0344175822225e420683b902e90446206811107761022088c111008215641cd840d03362154040c0d90101066e0888559073612cc41c80d900821564040840c82230444206896f0fb6066c25981d3074d066e3ed896f022210340e98d6910a906460fc8012831712cc4714177881a1c1c1dc87ee82eb1b0c474416785fa26da0a9c4bd01dd04d60198058825f0344507412b84060b741a586f88253042440a412384aa275a084c26904fd03c66b489b681df2c9c4db80af804e240c091890b015e034c07787b8815f048c48580f1107a003c2ea85a7004e240c05786b3120903c6091890b008203c41f38027120602bc482819f092618ec24481350211048e0138903015e01046b48905107a0364040810985e21ee2078c02712061d1407887b90e2e242c0578905147216bc2a085771ad220f2078c0270e8a240c05789050082156441e80d9170d03be2ac849307b6122409a863a815f0ee432440a380823462049c4910f3501ee35086c50d061a441e386f2801f12b425c84b7126e02dc00784b90cca1784240400f897212b4007830712bd003e25c84ad117e009c4a0847f0ab22ed4069818a800f003c0034079801e34fa02cc00f16d5015e1df80270781011e4ff84cf0cd1010602081cb038e03c405b81bf007a03942398a73015d00f60df807b007a02dc023403d807a024c33a8057021201e40df812300b2027421c80410d6a00f40e38179014604a409580ef034a2eea095c17918b62e0c63982b9047904a601e8041038e06840d180c702d62e9a03cc1bf00f20162091c05100af01040e381cb00ae03c601e81e680af06fc078831700ad03c601e81bf01e2077c33140f1807a024c33a83b7007a102402081c7037e04a403c82c5024624cc3a9895112120be435a8311123203c41a687f514fd048e0df803d076e04a41628041038e12bc4a380d9024504a62318178824700f402081c702f21d5c0b58ba70346316a063c29112a102be01e866281471bb43a5407b8082024c01e81c701450166492803d824600f43ff8bda807b037402081cb038e048c49f88e7015e116c485812900b2054c46d82a3007a122c5dc836f051e252c36e88f8807b048c0a980dd0082072c0e3893f045a01ec1568b71023e1b3c2bc86f5129634440b2825100790166057812301ba01040e581c7127e239c485812908b602dc0df80590256123c03d843912160a941f3893f11ce08b44a9846b0e7a22a40c0830512961224147841111f21b4c06381c50dea027c12b8347051205940ab823112b104ae0918bda80b3048c06e80410396071c49f88e712161d545fe85a51a9a2f6c02081c70246072c0578953037e35c43698059087222a202cc059008104a602081cb038e254c0ff81fd03ee1b4c3aa88a901a22ff434985a512362f6c6a680599ab2016402d860d00f5048e09180af088a0742091c1bf01ba29cc49681bf14e60ee402081c705ea06fc243831114e601040e38a6b008206fc53980af013a071c53d8041037e29cc4b7811f88e21adc49840af8082024c06e81cb038e02dc0df87c10f921ed43e58455077228bc23587c30f7603641c0823908e207842d985b70e3e169c2bd84d507ce02bc3db89310f720c5c1a084cb048e084c3d68181041a16740d682cf1989043e20a822b0dc103761dd8099804e2f6a02fc4b31121010602080b7025e2152020c0b7013201041b6805f021e0374259879a821f026402f80b7027e12b43d4409980be043c2568098823308a4303410f837e01e4020405f808202dc0df810f028a01e402f410f816e024c3d54041816e024c02087ab0082047c08c80b711220eec05b811f0082220c04e886705f206fc08c8891077222244438a2f045a140c4384041823e046405b81bf021e02742588881136e0ee41dd887d145e08b443481a90081043e04985fb021d047e04c84ad028a026204ec317013a110c22282c3093e19ba08cc0b70976282a049c13f01ba070c0e6809281bb070c0e68189016e06fc087884f14e62a04239883f01ba04640e680b70386211c41c8239108a2a7c131817681bb073405b81c3109e037408cc3bb0d8103760e680b7038606fc0c4810f150220fc5398473108e20e411c884f00f60d4422e84430632211406e861b02ed0376177888e816712c4443407b816e01ec058c841015b12cc024407b838e012462981c711ba070c3de81cb125206fc1dc80ad00f6111423a81950776243c0fe8921047207843a440ad8396071c49481bf14e62a5447f891f00920ee4243807b07760c444908585121d01ee05b8923038e21d2036c049096206d2033c0eb193101264b58beb00920ee4036404980ce27ac03d89e7009221ec05b81d9145e272c11c80ad062e0882056c23900ce04a44d7404980f6)))) (q (q (ReplayFast.packedGroup 6 0xbe434f86e30d0203bc21a86e480d701044ff87030d460bc43804035845a2382005c11119d6010403b8483009e076c01a82e505ce0acc14283671482029c133807f000219f46288c55180a309c5bf8c4d174a2ccc13e8225001500d6091803518a231541ce8c2680cf039408883bb05d6121418b831106320104004806702460d5c06c80eb10be21ac1168c9680cf0104004806b06ae08e4033406b8776106409786bf126208b40fa40658472044202cc7370e521e1c0548762808f03f44ff4025896204a200ec3e7022a012c1dd83b9085233ac0888083025a04dc0a880b901fe20a41aa80f9003a084c01282cb008201ac02c8297008e26dc1778064808f084c0918065008e217c4d182f10fc501966238ca101d631da023c2f905da131c023405999d601ac10980590762030c032870880d704441d780df0dae2d7c416405986da0f5c027837d1b32025c51a8059166e046c60440598222027c02c80c1021e0bc40d74059988603ac64f40258632121418b804119d6002403581751b320194012805880d7084c0888045013e32c4657822d0ae1016602882130226016469d8065075a05d40958045196d016605583b104b601aa025c0b708ee0ee4214804b1ad20764041812d02a202e424380ff105228845ce813e80970eec2ac8477016e0ee42148ceb1ad20764261848705d60144025802502720da405a803385f630ec5bd8ba1180230fc13d803305ae0162025c1d908ee121c6b480e3144206e40c38217016e0294025813f82ea1cfa097cadb036d027e35280d90e15015e25f80808047249402b813f013e2f8443b85ad0a5e008c01f8be9025d008e04f8bdb052e2f6c0118251027e015c5f088770b5a14bc135821a813f04fc5ed809f061e0b8209fcbdb022208b4396409f813e09045f3409f807e0f6c02b8bdb013e2ed40a2803b190a04fc08183970b5e15046b0815796b608020a2cc83101604161ca85830862323204fcbdb071a15641df840302ca0e2c5928157181a0a5c1b2405797b60e341078489124a0f6c068822b003a062c0a280d3176a156404f805704ae100c144838b020a1722107c92501a208ac107822181a62ed2107c01d000a1772015cbdb08520f9c0fc818b004e15bc246867700ba151c07c8107044200aa097c991043500ae5f08ab50b4a13ec015820e801f003c097402b801e00aa11dc00f0de908ce00788da8463003c346422b801e34b2113c00f08f5088600783928437003c615415d801e0572108c00f0e79080e0078a848403003c45441f7801e24d20f6c00f129d07a600788f883cf003c3d841df801e1d520ebc00f12a50746007899e839f003c46a41cd801e27720e5c00f1409071e0078892838b003c40f41c3801e1b4a0dfc00f0e35052e158803e823b050449240878de200ec4d1407580ea1e340b7874e80eb05a40b5894280430cbc373400f88fe2f6c0078027117d003e27a81c50296003c0e3811d037e00841f381c5010e0fba007c075001e17542d381c3087a0442010c1bf038e1124010811c838f04740e28b73029504760df811d09262f74017863a823b047445f41c3897207141a2411d801e17542bd8111023a070c01f411d837e07140a582010239071623f8d4b1249070e0e7871683830cac01f41bf8c7634d403a877b037e01d405b84e90a5501d61c68074837f0e342ea800f00e906f649c81bb8966281a0dbc9f5077627ea0d4c2290221068619f80ff124905de21b8d20826b0bbc088411d87ce05da08ccc39189e09f45be804f1746300c16a813480ab0444069822b072e16b4291824f049a01042d7852101ee015461c804f1746300c16a822301010156069811104560e5c2d6852302320152018c2cd0061015616680d3022208ac1cb85af0a42099c018c0411872015402780f716fa0b9c5d18c03165e2904047803106da06ea08cc11104660932060c60702321b22048c0d50325020e24d83d88103010453581a11232030404187bb0ab220fc1dc80810245020e0d08919023a0244041411d83520306392891a812324741dc84ad1235020e48980d30082048c041891b15a605f441f800f01221752041c1231226034c02081b7007e06fc02085e901de00ec36280c11ad2020c41f83af023a226a0dbc123122606dc07783130c360a8456681bd107d06fe32c8122836f048c1528acd1ad220fa0d4c3bb04f10686257891c805f00bc397418b805e13ba0bbc02f0bb10216017808482cf00bc2084145805e0a3a0a0c02f0519047e01789f6820700bc6b340ff805e1fa2058c02f04b1011e37d8046815b0cdc01f407589722f7403a8a9f0342044427a80ef05fa02b432f80ff068902b622f8465109d01d608884f5007e1a3c07782fd039e152c2ed84ad028a213c232848080db00bc08140498456044201fc0ad007e01b402487bd125235a44208ccf004e0ee449081d312450176017805c809301245f7406f8082034468f4049813a01240d1811100de076c02480b1096628bc487811f124611cc53980748163156405840758962247a037c07500de012203acccf007e0eec01387e080df12cc490403f895a0122017cb630282044403782eb0316013c0b38a9b145a06a452b8a4914fa00bc1b6803f00ea1dca0b3c4990282062c24a8497009e022409b806f08ae115422d840b0b36059a0a0c1770222) (q (ReplayFast.packedGroup 6 0x55a041c023176a014e0078d7103fe0d0c67280530111008e0208083124a008c0fe800f17b619dc224879e8107008c01586970ade2ed404181e9011e0802041cbb50d2e15bc04180918436023e024856f010b02e425a4083804600ac5ad40238d2e249401181bf1532074400b800f061607340eb856f17b6034419d80490106052c0428be1070621dc69987810b5a0944111850d0bc60272042c56f0092034400b81d700c608ec1c081690f01018e00b8062810715bc02480d1002e03045f080650476018e0b28b2504a203e42118cb28047249434b856f001e0c2c1158227190a086c024802301822f84032823b02ca094447b82931965016e43b85a50b5e179429980c48047008c0074027842215640e285730412079a011c08f02960b22008c14b017d003e49280230022003c5da8bdb17ce12cc0418027017a160c2b7854100b62d6c015803f0456035c048405b97b6009c00f856e8047004400780ef03ae15cc02d82010046089c5ed82a308d2009c2b780830af2160c6a684c90a820e041c1823b17c22c9407c85c700c60842041c023044e04d46514063804e15bc02d8201001e15cc05b8ae280b703bc01580df01020a8c0ef800f0ae600445ed80270ade00fc06a82031906041415f401197ce2f6c013819b0add003e007802b17ce2fa410d801109662d6c02d8be117b6009c2b78be90436008c11382a3026a1b7202dcbdb004e15bc01181fd00560504079802f00c632140b2805b02ba036a008c00f17ce2fa410d8bdb004e15bc011822703fa00ac0eb820100222f840a080f3005e018c642816500b608cc06d401188d2009c2b783e701060284008807e810711a40418011826a078a007cbe901ea003c04c856f034603dc0f481df0386008c11380050546034400b822f040200445f0808504762b7c2d6852f01d5004607d8010810b05941288599010903de259800f81ea2a640df81d1002e20740eb8169097e072c013856f001e08c429387810a5a10bc01182270afa04d415d40f592da07fc07a80f703a2075c54c881d039e05a404c856f001e0f340908be081ef02645f3856f12da03dc0ff80f5033e142411584b3043603441e68201045e2f840c0817681ef12cc3bd80c881eb12344ce803e81e7020c0a040ed810603fa015c02b1249037e49280238046037c5ed40eb845e09c2026c215009903a619d8662810b03bc11981a9057501f611d825102ca2f82031c96d0476055c03180e9010a08bc152849f15be16946428023044e344402d807d064213941a8817b030206540ea81c681d32f6c19e821a810b2f6c19d8be680c7020c5ed403f97b6018c19f81fb020603b408e803e80c715bc492808509fa008c132403f867e03a4075806301e6114401f864b013903ce0318d5e81d7086c075856f0046089a075cbe104a603ac47b85910ab603cc0a38bb481e715bc06a804910ed03b607483df1aa903ae11580e983422f6a06fc0270add035e0e2803b037d027e145809e818b12ac1e28124818712cc38940c1870608ac068821b03d6321205fc08f038102e6110856e816b12cc04040af84320a72055c14b011e0b0a054ca150966250a053c24b02210296124811081470be4088409f8636098201fc32d007d0276198803e80c7018c01f4097867200fa047c335007d020e199803e80ff122c01f407b8082061203cc3dd032101de020810a80df0104079406b8082090a033c46f0145016602080ec808b01040b040438082287a01ec041170d00d602080f48063010407b402d808209da00dc041031d006602083d6801700f403b4001809600741dc8ceb083e10a40888067001602743ff88eb05962894163830b0186127c14c8a410762114418e82190be60004022814300f5002e025801d077233ac20f842900ce039408883bb0016010400c801b00ee013c0ed803105f6087460b8ca518c62d245df80c5022e00b411b823501ae023c0218078806300c401a816911c208b449c40358f0e1bf41168c4c806303bc0b4876a803704441dd82ef136e03bc14b801a803308e4018825d05de03bc0b48018806308e40208c9b1932020c618401980821cc43b480d905e200240ed872080170eec025801d0772107c2148ceb00ce002c14b836d01ca04440208019015e006c03f8a2f03b600d401883d5017e043a01ac4b31379006e3b589b901a205a40d78c2e803301041dd804b003a0ee420f842919d6019c005829701ca044400c8077009e076c00d806b01b206f401a805880d7030408b8c4c803731ec59e8c0f17122ec4114801a80330eec025801d0772107c2148ceb00ce002c14b80e5022201ac0de806f0eee1cd43b0874d0f1628bc06c8229009e076c28c8c7d170a2ce45d68c0b0e4e05b41ff803b003101be020811100de0364004851903b605a418188f304523082037c88709662112035c041052e0db4025801d077233ac20f842900ce039408883bb045a00c40918a2f03b60b9c1ae80590292034409c8c2f02323122018c06b15be16bc2908031010201bc3994031945e00c4041c1db022d01ae02080d905e200245c38c5d170a2ce402781db0e3e05b45d680e91815002e072811119d6002c020806b0246020403f82f9139a21a410f877480ff01044d18767043e217a035c11108ea28bc02781db05ca0b9c159828506ce029c03f800100d6) (ReplayFast.packedGroup 6 0x5a021c0dd0ad9003e25984af00ce151469285770e9a03743a9400d8022006402980610076010c00686af09661a72006c04300a6003c427804f00da0032027c043001e014c02a885c801f01a402980d300860e6c027822f096600cc0078821084a040a027c06b0086013a035c06907360a5c0074069808601a400e84b300c501a602184af070d019600c884e80c70064448406180a6309402980d30b5e1504014404380a6066c1c080d30085013e259883a803f01fc00f404b92a228541e38796807b12cc38c403582b6082c3e94011802a0122004c0090115001e00c800707f60fdc1cd8011077a167c445401d8032212a003c0010966001c1fb87c701ba1f040cf839b012600f400e871e800f12cc0038acd004a0a8401a82c701dd00d60188025000e0e04151808100960e7414085a5006a2b7a025c38103360e3c2d685af0a46152c2a0804b056e029a021c23f009d00d6185819b01dd001e00385770a7a147c06c80cf0069001e1fd83f708020fc4259839b000e03744a48753055201e407c80c7114e171c5238066800f067c06c817d08ce0e6c49d874d01ca0184450882d008607742a28d250a9a013c03181e51ada032c07c8101012a0dc4292837f000e172a031c74d1276067c0308213105a2eaa030c51b09ae0ba40838819089e07ca020c0410361016e02086a8800b039c00240598082294a02bc041030501460208426809f010462b404b80820632023c0411b1d00fe02080aa8067010425a4031811e0012014c0410325009e02081aa804b01f40024021809e001200cc0610009005603480150595002e0b4817d00ed00262598750800b002c0318019001202140ac8005030e02840dc813b01c500160048021036600146c0402180121524002829c803f025c05840198106198a004c009003e002c0288011053a00a414f82730d71002600580690012008c00f800901ca002c04880dd039213fc038829f048e0fa46ca849f02aa02b41cc82191b3e113c00c81f101350026020801f004e002400582eb00610026010801f01ca0024013800b05d600040128049034a00cc4ff819b007605cc6be86a10d5e161c032846905b100ce3d2803b0d4d009606c8025008d008600f800b05d602440108031806200cc024804b10fa00fc4e6404b81661aa402b403380560122018c00113fd008600f8083000220240008021034a002c00f8091010e07240cb81ad19de11f414e80af05c600a40708a91036a0332010c00b003e0244175800101a600840e484ff032e06b46778059188200cc1fc85a2804301240cd803b00421b4435585830a8214e200fc063001702fc02d801f13de012c0358031001601940088074806301040188c9c8017002c04c80b480d7007c4f7804100960264123806b193200440f7406b8082012c04c8247197632e41698bc280b70ddc05c401f8096004403984410fce0ef2005c00b009601cc2208429021a05e46b583bc8017012c000814d0016251c00f80dd142a05bc64e803119d63262018c0a5192d007e000800b102a251c1de809900e602fc221843f010a007c0b4879102ce186c084401f80e6002c5038001102a0214444842d0a7a147c0698030801b04cc41b400b801602dc072400b8002053400480d90022002c03580b710e2007c03281351932016c00640bf8022198a05ec4af128d012e011808306b500160258004803b007400240338066001205cc13d000902de5658004816320a400240ab85f60012050c453000902762708004813328f4002409186220012047c4830009021623b800481070ee4002407d890a0012039c487000901860ec8004806f0254513803700c101ae0028a810cc501a618b800480c70c64002405b86160912029c0110ce9012600280530346219c00087ed02a6271c1dd83b9009226f2029c0f1000901260e989c0807f290c52d402b8082066c0bf4027945e0012011c3b70009007e427816f11210006002801f000206740cc849d093e11145398d94803f076c0024017800a01a4058829e802b03a4008c0010009003e4ff84b1096624bc0e98842800b249404c8bdb000a005c10880b7004e003c00886970ade02e400a82091ac2074429e8049122d005e002800f002215bc5da8015003e01ac29b8be11a9a171c07c8256802b2d6c008400f802a003c002855904260c2c0c4802700220c5425981cd19d2050a00ac00f000a156410980530616062401380110046005413685b917e612cc5c78b4f00e606fa00ac79f001d00160028bb50ade016c015803f0d2e321410d80170092005407c8d1c80b700ac1154011924a003c0eb8697002200ac25881f706760f9c02d85590262028202dc0410ae61a5c0f4856f009200440158085040100465ed808303be15bc34b81e9001e0c2c04081d708d2070c00b807d01a201240318be1070621dc0608d330b5e09442998011024a0d1c07c80fb00b6081410040638ade1a5c0f481d7095e07b402480d10046018c11d81e10ab2032203ec56f0d2e07a40ef81c3002e15cc06a89250092023c07c8c910a5a14c42ad852f050621dc03e826e811f1a5c0f48bdb03be15cc0e18017002b003c18a856f124a012434b801517c203040554015801e012406a8b2504760e046998251002a1e7a041c4fd001d008e5ed808300460624020856f1aa60242011c023007e))) (q (ReplayFast.packedGroup 5 0x15042998045000a099c0778179005200ec006873b00da19fa006c01501de05ac093803f17fe028c05d4005802a001c00280ef0336014c06983970b5e1504257842d00c9001600a800701de014c0cd800d000a0084069805700661b44453833f03f60222002c007002a03bc0cd800300a6020c00c8005001e211c0b380410e9d003e00a80ef0336000c02980570d99003614f8003001a020c497400d8106000c1574007800624e40418008800b00640264003801e0014006800307360ef401c81671259000e0078003000b0074007801700a6004c00f8015000e0374018802501b2067c077839b004e001403c840f190e04d404084af002a03bc3688949008e0e141408536804f005406e80d908de03bc25786d1018e00ec0ee401f802a007406e800f002e0364237801301de014c36a85a312a2011c016853d0a7e253428385110a9600dc1f88405064e23ec12881a904d5007600a800d0026014c00b80ef0d9600ec023853d0a2214fc2a5801501de250400380d908de00da00bc013001a005c00980dd00320074257884e8037006434e4013803e004c00d84b301ba069a00fc00f0036000e06e80030072053c14f401b8966009c00c8013001e0034387801b013a00bc00f8167052e027c0b84027801a24b200dc00d0ea1004e00d8053001e006401384bd00be00541f58031004a012401d839b08de0364023816303ba14dc01a81f9002628641c28cf905021a6201bc3a1074a10bc15e80a5057d009e00d800d0011006e00a804900a600ec007800d01ba12cc00c888702fa11bc06c804703ba14dc29f8207105a150c2a58027003627e402e80ed132a06a4405401b802a0124023853f0a1a00ec02d8657006e028c02c400f801e014c021804f0032006c025869d02be1b42025c04f00a60f1c00d800f003212cc357401b802a014c02780cf009200ec014853d0a3e0064021801b02d23374259808c80370054029804f00920064021801b0096213a00dc0cf007612bc425817d01b2006a027c56d0087003406e858f002a003c00c800d01ba0124029804308ce001c0278169108a1b2c06c857717b200ec29e853f085e14442a58051057a02941d2404f803203740068053009e211406c857710da01ba027c053001a0064259804381ba010a007c019009e15b40078053009e0e1c025c39b02be012a027c00f001a014c06e878b008725041e38886801f12cc007804301ba00643604043801a003c00bc0191089003e003800d0736014c0cf80d90966003c10680170e9a2284181815f01ca24f4614892d083a040a00bc053001a003c00384b3033e03740218bd902be0e1401a894907ba) (q (ReplayFast.packedGroup 3 0x18a007c4b3097a1a245bc8062801b0014001800d0966004a006c00700a600140018019001a281c444819b02fa14e4069807b0a7a010450985010f221224191811f133100362598004800f014c002800d0022001c00780030185004e00a89c0800f003400280130106001a009c053001f00ec015400d8012001400180830375001e25e803c800b014c0038005001a003c00a80d301de020c0cd80570da201b401988a6801f003400280031286000c4a384b1052e24ba006c015000e03bc0cd8053000e001406983970b5e1504010800d002a034c077842d005200ec564801a801b005420c8021000e014c06983970b5e) (ReplayFast.packedGroup 1 0x2000c00280dd004602a40028023000612f405e4005801a020c004800700a6001400784b3097a198c017856d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20615 : (runProg 6 (evenMask 217) (s20615,get4 s20615 0) p20615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h64 h68 h75 h76 h84 h96 h100 h104 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u71 (R u68 Z367 68) 71) 104)
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z190 u67 67) 68) u72 72) u84 84) u100 100)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have good : Claims4 f s20615 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5396 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u126 Z1546 126),Z5850,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2843,(R Z7401 u82 82),Z2843,Z2843⟩,Z4259⟩,⟨⟨(R (R Z700 u70 70) u74 74),Z5491,(R (R Z700 u70 70) u74 74),(R (R Z700 u70 70) u74 74)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6300,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7619,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩,Z4927⟩,⟨⟨Z1046,(R Z5610 u96 96),Z1046,Z1046⟩,⟨(R Z2264 u12 12),(R (R Z6895 u70 70) u74 74),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3441,Z5036⟩,⟨⟨(R u57 Z1248 57),(R (R Z5707 u100 100) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2509 57),(R Z7097 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713,Z5292⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5418 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u64 Z1616 64),(R (R Z6034 u70 70) u75 75),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 Z2911 116),(R (R Z7493 u82 82) u98 98),(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4383⟩,⟨⟨(R u71 Z739 71),(R Z5515 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2083,(R (R Z6370 u82 82) u98 98),Z2083,Z2083⟩,⟨(R (R u126 Z3210 126) u128 128),Z7701,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4957⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5626 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6936 u70 70),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3515,Z5198⟩,⟨⟨Z1346,Z5754,Z1346,Z1346⟩,⟨(R Z2635 u52 52),(R (R Z7205 u75 75) u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3757,Z5320⟩⟩,⟨⟨⟨(R (R Z464 u2 2) u12 12),(R Z5435 u96 96),(R (R Z464 u2 2) u12 12),(R (R Z464 u2 2) u12 12)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R Z6092 u70 70),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u121 Z2955 121),(R Z7530 u82 82),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4463 u96 96)⟩,⟨⟨(R u76 Z797 76),Z5567,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6494,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3317,Z7763,Z3317,Z3317⟩,(R Z4980 u96 96)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5642 u96 96) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2391 126),(R Z6976 u70 70),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3570,Z5233⟩,⟨⟨Z1395,(R Z5782 u127 127),Z1395,Z1395⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z7247 u75 75),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3808,(R Z5346 u96 96)⟩⟩,⟨⟨⟨Z625,Z5466,Z625,Z625⟩,⟨(R Z1921 u69 69),(R Z6224 u75 75),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z3020 57),Z7582,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4647 u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R Z5592 u96 96) u100 100),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨(R Z2237 u75 75),Z6600,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3378,Z5014⟩,⟨⟨(R u71 Z1175 71),(R Z5670 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2448 u127 127),(R (R Z7049 u74 74) u75 75),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3644,Z5262⟩,⟨⟨Z1461,Z5821,Z1461,Z1461⟩,⟨(R u126 Z2807 126),(R Z7314 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3868,(R Z5372 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5400,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1557,Z5858,Z1557,Z1557⟩,⟨Z2858,Z7414,Z2858,Z2858⟩,Z4303⟩,⟨⟨(R (R Z704 u70 70) u74 74),(R Z5502 u127 127),(R (R Z704 u70 70) u74 74),(R (R Z704 u70 70) u74 74)⟩,⟨(R u71 Z2016 71),Z6310,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7637,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4933⟩,⟨⟨Z1064,(R Z5614 u96 96),Z1064,Z1064⟩,⟨Z2271,(R (R Z6911 u70 70) u75 75),Z2271,Z2271⟩,Z3451,(R Z5041 u127 127)⟩,⟨⟨Z1288,(R Z5724 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2538 121),(R Z7103 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719,Z5301⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5423,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1723,(R Z6042 u70 70),Z1723,Z1723⟩,⟨(R u116 (R u104 Z2923 104) 116),(R Z7500 u82 82),(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩,(R Z4419 u127 127)⟩,⟨⟨(R u71 Z751 71),(R Z5519 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2097 57),Z6408,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,Z7719,Z3231,Z3231⟩,Z4962⟩,⟨⟨Z1104,(R Z5630 u96 96),Z1104,Z1104⟩,⟨Z2336,(R Z6940 u70 70),Z2336,Z2336⟩,Z3524,Z5203⟩,⟨⟨Z1363,(R Z5760 u127 127),Z1363,Z1363⟩,⟨(R u116 Z2645 116),(R Z7217 u75 75),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3778,Z5325⟩⟩,⟨⟨⟨(R Z517 u12 12),(R Z5439 u96 96),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1820,(R (R Z6114 u74 74) u82 82),Z1820,Z1820⟩,⟨(R u121 Z2959 121),(R (R Z7539 u82 82) u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4503 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5576 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2187 u74 74) u98 98),Z6524,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3321,Z7781,Z3321,Z3321⟩,(R Z4984 u96 96)⟩,⟨⟨(R u7 Z1146 7),(R Z5647 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,(R Z6988 u70 70),Z2402,Z2402⟩,Z3579,(R Z5239 u96 96)⟩,⟨⟨Z1401,(R Z5788 u127 127),Z1401,Z1401⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7258 u75 75),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3833,(R Z5350 u96 96)⟩⟩,⟨⟨⟨(R Z649 u69 69),Z5474,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1931,(R Z6240 u82 82),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z7590,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4679⟩,⟨⟨(R (R Z969 u67 67) u81 81),(R (R (R Z5597 u96 96) u100 100) u127 127),(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R Z2241 u75 75),Z6708,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3386,Z5019⟩,⟨⟨(R u20 Z1193 20),(R (R Z5679 u100 100) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2452 u127 127),(R Z7061 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3653,Z5271⟩,⟨⟨(R (R Z1471 u30 30) u61 61),Z5830,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2815 126),Z7337,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4069 u96 96),Z5378⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5407 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1600 u96 96),Z5864,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2873 u127 127),Z7428,(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4331⟩,⟨⟨(R u7 Z713 7),(R Z5507 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2022 71),Z6328,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3198 126),Z7675,(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4943⟩,⟨⟨(R (R Z1074 u69 69) u81 81),(R Z5618 u96 96),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨(R u76 Z2278 76),(R Z6920 u70 70),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3469,Z5049⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z5739,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7139 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3737,(R Z5306 u127 127)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1737 u2 2),(R Z6052 u70 70),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u57 Z2946 57),(R Z7515 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4431 u96 96)⟩,⟨⟨Z774,Z5540,Z774,Z774⟩,⟨(R u121 Z2115 121),Z6448,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7734,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4966 u96 96)⟩,⟨⟨(R (R Z1125 u70 70) u82 82),(R Z5634 u96 96),(R (R Z1125 u70 70) u82 82),(R (R Z1125 u70 70) u82 82)⟩,⟨Z2346,(R (R Z6953 u70 70) u82 82),Z2346,Z2346⟩,Z3533,Z5212⟩,⟨⟨Z1369,Z5768,Z1369,Z1369⟩,⟨Z2658,(R Z7223 u75 75),Z2658,Z2658⟩,Z3784,Z5338⟩⟩,⟨⟨⟨(R u76 (R u68 Z590 68) 76),(R Z5447 u100 100),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1871,(R Z6168 u74 74),Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z7548 u82 82),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4531⟩,⟨⟨(R u20 Z877 20),(R Z5583 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2194,Z6542,Z2194,Z2194⟩,⟨Z3326,Z7819,Z3326,Z3326⟩,(R Z4988 u96 96)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5651 u96 96) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2413,(R Z7003 u70 70),Z2413,Z2413⟩,Z3594,(R Z5243 u96 96)⟩,⟨⟨(R u20 Z1409 20),(R Z5801 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2761,(R Z7279 u75 75),Z2761,Z2761⟩,Z3854,(R Z5354 u100 100)⟩⟩,⟨⟨⟨Z654,(R Z5480 u127 127),Z654,Z654⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6256,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7596,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4711⟩,⟨⟨(R u20 Z981 20),(R Z5601 u96 96),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2245,(R (R (R Z6887 u70 70) u74 74) u82 82),Z2245,Z2245⟩,Z3415,Z5023⟩,⟨⟨Z1206,(R Z5694 u100 100),Z1206,Z1206⟩,⟨(R u64 Z2464 64),(R Z7073 u74 74),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3674,(R Z5276 u127 127)⟩,⟨⟨Z1496,(R Z5836 u127 127),Z1496,Z1496⟩,⟨Z2825,Z7358,Z2825,Z2825⟩,Z4191,Z5383⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R Z5414 u127 127),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5870 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2878,Z7455,Z2878,Z2878⟩,(R Z4367 u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5511 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R (R Z2078 u72 72) u100 100) 104),(R Z6356 u82 82),(R u104 (R (R Z2078 u72 72) u100 100) 104),(R u104 (R (R Z2078 u72 72) u100 100) 104)⟩,⟨(R u126 Z3206 126),Z7690,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4951 u127 127)⟩,⟨⟨Z1079,(R Z5622 u96 96),Z1079,Z1079⟩,⟨(R u76 Z2287 76),(R (R Z6924 u70 70) u98 98),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3503,(R Z5055 u127 127)⟩,⟨⟨(R (R Z1338 u74 74) u82 82),(R Z5746 u127 127),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R Z2611 u82 82) u98 98),(R Z7184 u75 75),(R (R Z2611 u82 82) u98 98),(R (R Z2611 u82 82) u98 98)⟩,Z3750,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5431 u96 96) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1773,(R Z6068 u70 70),Z1773,Z1773⟩,⟨(R u121 Z2950 121),(R (R Z7523 u82 82) u98 98),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4447 u96 96)⟩,⟨⟨(R Z783 u12 12),(R Z5558 u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2151,Z6468,Z2151,Z2151⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7750,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩,Z4975⟩,⟨⟨Z1129,(R Z5638 u96 96),Z1129,Z1129⟩,⟨(R u126 Z2384 126),(R (R Z6963 u70 70) u98 98),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564,Z5220⟩,⟨⟨(R Z1391 u75 75),Z5774,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u116 Z2697 116),(R Z7238 u75 75),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3801,(R Z5342 u96 96)⟩⟩,⟨⟨⟨Z599,Z5458,Z599,Z599⟩,⟨Z1899,(R Z6188 u75 75),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7578,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4551 u127 127)⟩,⟨⟨(R u20 Z926 20),(R (R Z5588 u96 96) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2210,Z6568,Z2210,Z2210⟩,⟨Z3372,Z7850,Z3372,Z3372⟩,(R Z5000 u100 100)⟩,⟨⟨(R u71 Z1169 71),(R Z5663 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2428,(R Z7018 u70 70),Z2428,Z2428⟩,Z3613,(R Z5247 u100 100)⟩,⟨⟨(R u76 Z1430 76),Z5812,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2770,(R Z7299 u98 98),Z2770,Z2770⟩,Z3862,(R Z5361 u100 100)⟩⟩,⟨⟨⟨(R (R Z676 u30 30) u46 46),Z5486,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u7 Z1993 7),Z6284,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z7602,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4727 u127 127)⟩,⟨⟨Z1023,(R Z5606 u96 96),Z1023,Z1023⟩,⟨Z2253,(R (R Z6891 u70 70) u74 74),Z2253,Z2253⟩,Z3425,(R Z5028 u127 127)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z5701 u100 100) u127 127),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R u104 Z2495 104),(R Z7078 u74 74),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3707,Z5282⟩,⟨⟨(R u126 Z1535 126),(R Z5842 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2834,Z7377,Z2834,Z2834⟩,Z4231,Z5388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5397,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1547 u96 96),(R Z5851 u127 127),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2852,(R (R Z7403 u82 82) u98 98),Z2852,Z2852⟩,(R Z4263 u96 96)⟩,⟨⟨(R Z701 u74 74),(R Z5493 u127 127),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6304,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u116 Z3106 116),Z7620,(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4928⟩,⟨⟨Z1049,(R Z5611 u96 96),Z1049,Z1049⟩,⟨(R Z2265 u12 12),(R (R Z6897 u70 70) u74 74),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3443,Z5037⟩,⟨⟨(R u121 Z1265 121),Z5712,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2512 57),(R Z7098 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715,Z5296⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5419 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u64 Z1626 64),(R (R Z6036 u70 70) u75 75),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u104 Z2914 104),(R Z7494 u82 82),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4387⟩,⟨⟨(R u71 Z740 71),(R Z5516 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u57 Z2086 57),(R Z6386 u82 82),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),(R Z7708 u98 98),(R u64 Z3219 64),(R u64 Z3219 64)⟩,Z4959⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5627 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6937 u70 70),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3519,Z5199⟩,⟨⟨Z1347,Z5755,Z1347,Z1347⟩,⟨(R Z2637 u52 52),(R (R (R Z7207 u75 75) u82 82) u98 98),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3763,Z5321⟩⟩,⟨⟨⟨Z509,(R Z5436 u96 96),Z509,Z509⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R Z6100 u70 70),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R u121 Z2956 121),(R (R Z7531 u82 82) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4467 u96 96) u127 127)⟩,⟨⟨(R (R Z808 u72 72) u96 96),Z5570,(R (R Z808 u72 72) u96 96),(R (R Z808 u72 72) u96 96)⟩,⟨(R Z2183 u98 98),Z6500,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3318,Z7767,Z3318,Z3318⟩,(R Z4981 u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z5644 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2393 126),(R Z6978 u70 70),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3572,(R (R Z5235 u96 96) u100 100)⟩,⟨⟨(R u20 Z1396 20),Z5784,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z7250 u75 75),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3809,(R Z5347 u96 96)⟩⟩,⟨⟨⟨Z635,Z5467,Z635,Z635⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6232 u75 75),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4659⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R Z5593 u96 96) u100 100),(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R Z2238 u75 75),Z6652,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3382,Z5015⟩,⟨⟨Z1177,(R (R Z5671 u100 100) u127 127),Z1177,Z1177⟩,⟨Z2449,(R Z7058 u74 74),Z2449,Z2449⟩,Z3645,Z5263⟩,⟨⟨Z1464,(R Z5822 u127 127),Z1464,Z1464⟩,⟨(R u126 Z2809 126),(R Z7316 u82 82),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3875,Z5373⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5401,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1560,(R Z5859 u127 127),Z1560,Z1560⟩,⟨Z2863,(R Z7415 u98 98),Z2863,Z2863⟩,(R Z4311 u127 127)⟩,⟨⟨Z705,Z5503,Z705,Z705⟩,⟨(R u71 Z2018 71),Z6316,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7646,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4935⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z5615 u96 96),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u76 Z2272 76),(R (R Z6913 u70 70) u75 75),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3454,Z5042⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5731 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2544 121),(R Z7112 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3726,(R Z5302 u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),Z5424,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,⟨Z1724,(R Z6044 u70 70),Z1724,Z1724⟩,⟨(R u57 Z2939 57),(R Z7506 u82 82),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4423 u96 96) u100 100)⟩,⟨⟨(R Z754 u75 75),(R (R Z5520 u96 96) u127 127),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u57 Z2100 57),Z6416,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3237 u61 61),Z7727,(R Z3237 u61 61),(R Z3237 u61 61)⟩,Z4963⟩,⟨⟨Z1106,(R (R Z5631 u96 96) u127 127),Z1106,Z1106⟩,⟨Z2342,(R Z6942 u70 70),Z2342,Z2342⟩,Z3527,Z5206⟩,⟨⟨Z1365,Z5761,Z1365,Z1365⟩,⟨(R u116 Z2646 116),(R Z7218 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3780,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R Z518 u12 12),(R Z5440 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6130 u74 74),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2960 121),(R (R Z7540 u82 82) u98 98),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4515⟩,⟨⟨(R u20 Z866 20),Z5579,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6532,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3322,Z7783,Z3322,Z3322⟩,(R Z4985 u96 96)⟩,⟨⟨(R u7 Z1148 7),(R Z5648 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2404,(R Z6995 u70 70),Z2404,Z2404⟩,Z3589,(R Z5240 u96 96)⟩,⟨⟨(R u20 Z1403 20),(R Z5795 u127 127),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7261 u75 75),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3835,(R (R Z5351 u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R Z650 u69 69) u73 73),Z5475,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6244,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3031 57),Z7591,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4683⟩,⟨⟨(R u20 Z971 20),(R Z5598 u96 96),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2242,(R (R (R Z6884 u70 70) u74 74) u75 75),Z2242,Z2242⟩,Z3388,(R Z5020 u127 127)⟩,⟨⟨(R u20 Z1195 20),(R (R Z5686 u100 100) u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R Z2453 u127 127),(R Z7062 u74 74),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3656,Z5272⟩,⟨⟨(R (R Z1472 u30 30) u61 61),(R Z5831 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2816 126),Z7347,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4071 u96 96),Z5380⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5410,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5865 u127 127),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2875 u127 127),Z7430,(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4343⟩,⟨⟨(R u7 Z714 7),(R Z5508 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2023 71),Z6334,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3199 126),Z7682,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4945⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z5619 u96 96),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2280,(R Z6921 u70 70),Z2280,Z2280⟩,Z3470,(R Z5050 u127 127)⟩,⟨⟨(R (R Z1314 u30 30) u58 58),Z5741,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7173 u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3738,Z5308⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5428,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1765,(R Z6056 u70 70),Z1765,Z1765⟩,⟨(R u57 Z2947 57),(R Z7516 u82 82),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4435 u96 96)⟩,⟨⟨(R Z779 u12 12),Z5544,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u121 Z2121 121),Z6452,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7735,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩,Z4968⟩,⟨⟨(R Z1126 u70 70),(R Z5635 u96 96),(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u126 Z2377 126),(R (R Z6955 u70 70) u82 82),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534,Z5213⟩,⟨⟨(R Z1388 u75 75),Z5769,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2665,(R Z7224 u75 75),Z2665,Z2665⟩,Z3786,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u76 Z591 76),(R Z5452 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1879,(R Z6172 u75 75),Z1879,Z1879⟩,⟨(R u121 Z2964 121),(R Z7554 u82 82),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4539⟩,⟨⟨(R u20 Z879 20),(R Z5585 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2196,Z6548,Z2196,Z2196⟩,⟨Z3337,Z7820,Z3337,Z3337⟩,(R Z4989 u96 96)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5652 u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2415,(R Z7005 u70 70),Z2415,Z2415⟩,Z3595,(R Z5244 u96 96)⟩,⟨⟨(R u20 Z1412 20),Z5805,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2766,(R Z7287 u75 75),Z2766,Z2766⟩,Z3858,(R Z5355 u100 100)⟩⟩,⟨⟨⟨Z657,Z5481,Z657,Z657⟩,⟨(R (R Z1975 u70 70) u98 98),Z6260,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u121 Z3046 121),(R Z7597 u98 98),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4715⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R Z5602 u96 96),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z2247,(R (R Z6888 u70 70) u74 74),Z2247,Z2247⟩,Z3417,Z5024⟩,⟨⟨Z1212,(R Z5696 u100 100),Z1212,Z1212⟩,⟨(R u104 Z2482 104),(R (R Z7074 u74 74) u98 98),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3675,Z5277⟩,⟨⟨Z1498,(R Z5837 u127 127),Z1498,Z1498⟩,⟨Z2826,Z7363,Z2826,Z2826⟩,Z4197,Z5384⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),Z5415,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1611,(R Z5871 u127 127),Z1611,Z1611⟩,⟨(R u64 Z2887 64),Z7457,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4369 u96 96)⟩,⟨⟨(R u7 Z722 7),(R Z5512 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R Z6358 u82 82),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨(R u126 Z3207 126),Z7691,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4952⟩,⟨⟨Z1082,(R Z5623 u96 96),Z1082,Z1082⟩,⟨Z2295,(R Z6925 u70 70),Z2295,Z2295⟩,Z3505,(R Z5056 u127 127)⟩,⟨⟨(R (R Z1339 u74 74) u82 82),Z5748,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2613,(R Z7193 u75 75),Z2613,Z2613⟩,Z3752,(R Z5314 u96 96)⟩⟩,⟨⟨⟨Z459,(R Z5432 u96 96),Z459,Z459⟩,⟨Z1777,(R (R Z6070 u70 70) u98 98),Z1777,Z1777⟩,⟨(R u121 Z2952 121),(R Z7524 u82 82),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4451 u96 96)⟩,⟨⟨(R Z784 u12 12),Z5559,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6472,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7751,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,Z4977⟩,⟨⟨(R u7 Z1132 7),(R Z5639 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2386 126),(R Z6965 u70 70),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566,(R Z5222 u96 96)⟩,⟨⟨(R Z1392 u75 75),Z5777,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u116 Z2703 116),(R Z7239 u75 75),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3803,(R Z5343 u96 96)⟩⟩,⟨⟨⟨Z609,Z5462,Z609,Z609⟩,⟨Z1905,(R Z6192 u75 75),Z1905,Z1905⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7579,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4575⟩,⟨⟨Z928,(R (R Z5589 u96 96) u100 100),Z928,Z928⟩,⟨Z2220,Z6576,Z2220,Z2220⟩,Z3373,Z5010⟩,⟨⟨(R u71 Z1171 71),(R Z5665 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2432,(R Z7024 u70 70),Z2432,Z2432⟩,Z3620,(R Z5252 u100 100)⟩,⟨⟨(R u76 Z1436 76),(R Z5815 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2800 126),Z7300,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863,(R (R Z5362 u100 100) u127 127)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),(R Z5487 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1995 7),Z6292,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),(R Z7608 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4731 u127 127)⟩,⟨⟨Z1032,(R (R Z5607 u96 96) u127 127),Z1032,Z1032⟩,⟨Z2254,(R (R Z6892 u70 70) u74 74),Z2254,Z2254⟩,Z3427,Z5029⟩,⟨⟨Z1235,(R Z5703 u100 100),Z1235,Z1235⟩,⟨(R u104 Z2498 104),(R (R Z7085 u74 74) u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3708,(R Z5284 u127 127)⟩,⟨⟨(R u126 Z1536 126),Z5844,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2836,Z7385,Z2836,Z2836⟩,Z4239,Z5390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5398,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1553,(R Z5852 u127 127),Z1553,Z1553⟩,⟨Z2854,(R Z7407 u82 82),Z2854,Z2854⟩,Z4291⟩,⟨⟨(R Z702 u70 70),Z5497,(R Z702 u70 70),(R Z702 u70 70)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6306,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u116 Z3117 116),Z7622,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4929⟩,⟨⟨Z1053,(R Z5612 u96 96),Z1053,Z1053⟩,⟨(R Z2266 u12 12),(R (R Z6898 u70 70) u74 74),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3445,Z5039⟩,⟨⟨(R u121 Z1268 121),Z5715,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2518 57),(R (R Z7099 u74 74) u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716,(R Z5297 u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5421,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1663 1),(R Z6038 u70 70),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z7495 u82 82),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4399⟩,⟨⟨(R u71 Z745 71),(R Z5517 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2089 57),(R Z6400 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3220 64),Z7714,(R u64 Z3220 64),(R u64 Z3220 64)⟩,Z4960⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5628 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2321 u61 61),(R (R Z6938 u70 70) u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3521,Z5201⟩,⟨⟨Z1349,Z5757,Z1349,Z1349⟩,⟨(R Z2638 u52 52),(R (R Z7211 u75 75) u82 82),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3775,Z5322⟩⟩,⟨⟨⟨(R Z514 u12 12),(R Z5437 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),(R Z6108 u74 74),(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u121 Z2957 121),(R Z7533 u82 82),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4471 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5571 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2185 u74 74),Z6508,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3319,Z7778,Z3319,Z3319⟩,(R Z4982 u96 96)⟩,⟨⟨(R u7 Z1143 7),(R Z5645 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2394 126),(R Z6985 u70 70),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3574,(R Z5237 u96 96)⟩,⟨⟨Z1398,(R Z5785 u127 127),Z1398,Z1398⟩,⟨Z2735,(R Z7253 u75 75),Z2735,Z2735⟩,Z3823,(R Z5348 u96 96)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u73 73),Z5471,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6234,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u57 Z3022 57),Z7588,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4663⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z5595 u96 96) u100 100),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R Z2239 u75 75),Z6664,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3384,Z5016⟩,⟨⟨Z1182,(R Z5676 u100 100),Z1182,Z1182⟩,⟨(R Z2450 u127 127),(R Z7059 u74 74),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3647,(R Z5267 u127 127)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z5826,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2812 126),Z7322,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3880,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5402 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1566,(R Z5861 u127 127),Z1566,Z1566⟩,⟨Z2864,Z7417,Z2864,Z2864⟩,Z4313⟩,⟨⟨(R u7 Z707 7),Z5504,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2019 71),(R Z6318 u98 98),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7654,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4939 u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u81 81),(R (R Z5616 u96 96) u127 127),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2274,(R (R Z6918 u70 70) u82 82),Z2274,Z2274⟩,Z3456,Z5045⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5737 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2560,(R Z7131 u74 74),Z2560,Z2560⟩,Z3729,Z5304⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5425,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1726,(R (R Z6046 u70 70) u82 82),Z1726,Z1726⟩,⟨(R u57 Z2941 57),(R Z7512 u82 82),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4427 u96 96)⟩,⟨⟨Z758,(R Z5530 u100 100),Z758,Z758⟩,⟨(R u57 Z2102 57),Z6428,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7729,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,Z4964⟩,⟨⟨(R (R Z1123 u70 70) u82 82),(R Z5632 u96 96),(R (R Z1123 u70 70) u82 82),(R (R Z1123 u70 70) u82 82)⟩,⟨Z2344,(R (R Z6950 u70 70) u82 82),Z2344,Z2344⟩,Z3530,(R Z5207 u127 127)⟩,⟨⟨Z1367,Z5766,Z1367,Z1367⟩,⟨(R u116 Z2647 116),(R (R Z7219 u75 75) u98 98),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3782,(R Z5327 u96 96)⟩⟩,⟨⟨⟨Z519,(R Z5441 u96 96),Z519,Z519⟩,⟨(R (R (R Z1841 u4 4) u40 40) u52 52),(R Z6132 u74 74),(R (R (R Z1841 u4 4) u40 40) u52 52),(R (R (R Z1841 u4 4) u40 40) u52 52)⟩,⟨(R u121 Z2961 121),(R (R Z7542 u82 82) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4523⟩,⟨⟨(R u20 Z868 20),(R Z5580 u127 127),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z2189,Z6536,Z2189,Z2189⟩,⟨Z3323,Z7791,Z3323,Z3323⟩,(R Z4986 u96 96)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5649 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2407,(R Z6997 u70 70),Z2407,Z2407⟩,Z3591,(R Z5241 u96 96)⟩,⟨⟨(R u20 Z1405 20),Z5796,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7262 u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3837,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R (R Z651 u69 69) u73 73),Z5477,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6248,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7593,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4691 u127 127)⟩,⟨⟨(R u20 Z972 20),(R Z5599 u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2243,(R (R Z6885 u70 70) u74 74),Z2243,Z2243⟩,Z3412,Z5021⟩,⟨⟨(R u20 Z1199 20),(R Z5691 u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2454,(R Z7064 u74 74),Z2454,Z2454⟩,Z3658,Z5274⟩,⟨⟨Z1487,Z5833,Z1487,Z1487⟩,⟨(R u126 Z2818 126),Z7349,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4111,(R Z5381 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5411 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5867 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2876 u127 127),Z7438,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4347⟩,⟨⟨(R u7 Z716 7),(R (R Z5509 u96 96) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z2064 104),Z6340,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3204 126),Z7688,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4946⟩,⟨⟨Z1076,(R Z5620 u96 96),Z1076,Z1076⟩,⟨(R u76 Z2281 76),(R Z6922 u70 70),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3471,Z5052⟩,⟨⟨(R Z1336 u82 82),(R Z5742 u127 127),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7179 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3739,(R Z5309 u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5429,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1767,(R Z6060 u70 70),Z1767,Z1767⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7518 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4439 u96 96)⟩,⟨⟨(R Z780 u12 12),Z5549,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2136,Z6456,Z2136,Z2136⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7737,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩,Z4971⟩,⟨⟨(R (R Z1127 u70 70) u82 82),(R Z5636 u96 96),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R u126 Z2380 126),(R Z6961 u70 70),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550,Z5216⟩,⟨⟨Z1389,Z5772,Z1389,Z1389⟩,⟨(R u116 Z2693 116),(R Z7232 u75 75),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3789,(R (R Z5340 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u76 (R u68 Z592 68) 76),(R (R Z5453 u100 100) u127 127),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1885,(R Z6176 u75 75),Z1885,Z1885⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7563 u82 82),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4543⟩,⟨⟨Z882,(R Z5586 u127 127),Z882,Z882⟩,⟨Z2198,Z6554,Z2198,Z2198⟩,⟨Z3339,Z7837,Z3339,Z3339⟩,(R (R Z4990 u96 96) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R Z5658 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2423,(R (R Z7012 u70 70) u98 98),Z2423,Z2423⟩,Z3596,(R Z5245 u96 96)⟩,⟨⟨(R u76 Z1423 76),Z5809,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2767,Z7297,Z2767,Z2767⟩,Z3859,(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z663,Z5483,Z663,Z663⟩,⟨Z1977,Z6268,Z1977,Z1977⟩,⟨(R u121 Z3047 121),Z7599,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4719 u127 127)⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u52 52),(R Z5603 u96 96),(R (R u20 (R Z994 u4 4) 20) u52 52),(R (R u20 (R Z994 u4 4) 20) u52 52)⟩,⟨Z2248,(R (R Z6889 u70 70) u74 74),Z2248,Z2248⟩,Z3422,Z5026⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z5697 u100 100) u127 127),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,⟨(R u104 Z2485 104),(R Z7075 u74 74),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3677,Z5278⟩,⟨⟨Z1499,Z5838,Z1499,Z1499⟩,⟨Z2827,Z7364,Z2827,Z2827⟩,(R Z4203 u96 96),Z5386⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R Z5416 u127 127),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1612,(R Z5872 u127 127),Z1612,Z1612⟩,⟨(R u104 Z2907 104),Z7473,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4371 u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z5513 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 (R (R Z2081 u72 72) u100 100) 104),(R Z6362 u82 82),(R u104 (R (R Z2081 u72 72) u100 100) 104),(R u104 (R (R Z2081 u72 72) u100 100) 104)⟩,⟨(R u126 Z3208 126),Z7693,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4953 u96 96)⟩,⟨⟨Z1088,(R (R Z5624 u96 96) u127 127),Z1088,Z1088⟩,⟨Z2310,(R Z6926 u70 70),Z2310,Z2310⟩,Z3509,Z5193⟩,⟨⟨(R (R Z1340 u74 74) u82 82),(R Z5749 u127 127),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2632,(R Z7196 u75 75),Z2632,Z2632⟩,Z3754,Z5317⟩⟩,⟨⟨⟨(R (R Z461 u2 2) u12 12),(R Z5433 u96 96),(R (R Z461 u2 2) u12 12),(R (R Z461 u2 2) u12 12)⟩,⟨Z1787,(R Z6080 u70 70),Z1787,Z1787⟩,⟨(R u121 Z2953 121),(R Z7527 u82 82),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4455 u96 96)⟩,⟨⟨(R u76 Z785 76),Z5564,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6484,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7753,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4978 u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z5640 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2388 126),(R Z6967 u70 70),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3568,Z5227⟩,⟨⟨(R Z1393 u75 75),(R Z5778 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z7241 u75 75),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3805,(R Z5344 u96 96)⟩⟩,⟨⟨⟨Z620,(R Z5463 u127 127),Z620,Z620⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6200 u75 75),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z3018,(R Z7580 u98 98),Z3018,Z3018⟩,(R Z4587 u127 127)⟩,⟨⟨Z943,(R (R Z5590 u96 96) u100 100),Z943,Z943⟩,⟨Z2226,Z6580,Z2226,Z2226⟩,Z3375,(R Z5011 u127 127)⟩,⟨⟨(R u71 Z1172 71),(R Z5667 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2434,(R Z7031 u70 70),Z2434,Z2434⟩,Z3632,(R Z5256 u100 100)⟩,⟨⟨(R (R Z1442 u84 84) u96 96),(R Z5816 u127 127),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u126 Z2803 126),Z7301,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3864,Z5363⟩⟩,⟨⟨⟨(R (R Z678 u30 30) u46 46),Z5488,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1996 7),(R Z6294 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),(R Z7611 u98 98),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4921⟩,⟨⟨Z1038,(R Z5608 u96 96),Z1038,Z1038⟩,⟨Z2256,(R (R (R Z6893 u70 70) u74 74) u98 98),Z2256,Z2256⟩,Z3428,Z5034⟩,⟨⟨(R u57 Z1239 57),(R (R Z5704 u100 100) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2503 u128 128),(R (R (R Z7087 u74 74) u82 82) u98 98),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3710,Z5290⟩,⟨⟨(R u126 Z1544 126),(R Z5846 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2839,Z7387,Z2839,Z2839⟩,Z4243,Z5393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5399,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1554,(R Z5856 u127 127),Z1554,Z1554⟩,⟨Z2855,Z7413,Z2855,Z2855⟩,Z4299⟩,⟨⟨(R (R Z703 u70 70) u74 74),(R Z5498 u127 127),(R (R Z703 u70 70) u74 74),(R (R Z703 u70 70) u74 74)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6308,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z3120 u128 128),Z7629,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4931⟩,⟨⟨Z1058,(R Z5613 u96 96),Z1058,Z1058⟩,⟨Z2269,(R (R Z6900 u70 70) u74 74),Z2269,Z2269⟩,Z3446,Z5040⟩,⟨⟨(R u121 Z1274 121),(R Z5716 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2535 121),(R Z7101 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718,Z5298⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5422,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1666 1),(R Z6040 u70 70),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2917 116),(R Z7497 u82 82),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4411⟩,⟨⟨(R u71 Z746 71),(R Z5518 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2095 57),Z6404,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3221 64),Z7717,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4961⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5629 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2334,(R Z6939 u70 70),Z2334,Z2334⟩,Z3522,Z5202⟩,⟨⟨Z1358,Z5759,Z1358,Z1358⟩,⟨(R u116 Z2642 116),(R Z7216 u75 75),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3776,Z5324⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z5438 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z6112 u74 74),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R u121 Z2958 121),(R Z7535 u82 82),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4499 u100 100)⟩,⟨⟨(R u1 Z817 1),Z5575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2186 u74 74) u98 98),Z6512,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3320,Z7779,Z3320,Z3320⟩,(R Z4983 u96 96)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5646 u96 96) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R Z6986 u70 70),Z2401,Z2401⟩,Z3575,(R Z5238 u96 96)⟩,⟨⟨(R u20 Z1399 20),(R Z5787 u127 127),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7256 u75 75),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3830,(R Z5349 u96 96)⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u73 73),(R Z5472 u127 127),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1924,Z6236,Z1924,Z1924⟩,⟨(R u57 Z3029 57),(R Z7589 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4671 u127 127)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5596 u96 96) u100 100),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z2240 u75 75),Z6672,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3385,Z5018⟩,⟨⟨Z1184,(R Z5678 u100 100),Z1184,Z1184⟩,⟨(R Z2451 u127 127),(R (R Z7060 u74 74) u98 98),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3649,Z5268⟩,⟨⟨(R (R Z1470 u30 30) u61 61),(R Z5827 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2813 126),Z7326,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3881,Z5376⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5406,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1574,(R Z5862 u127 127),Z1574,Z1574⟩,⟨(R Z2872 u127 127),Z7419,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4319 u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z5505 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2021 71),Z6324,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),Z7674,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4942⟩,⟨⟨(R Z1073 u69 69),(R Z5617 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u76 Z2275 76),(R Z6919 u70 70),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3458,(R Z5046 u127 127)⟩,⟨⟨(R Z1312 u58 58),Z5738,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7138 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3733,Z5305⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5426,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1729,(R (R Z6048 u70 70) u82 82),Z1729,Z1729⟩,⟨(R u57 Z2945 57),(R (R Z7514 u82 82) u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4429 u96 96)⟩,⟨⟨Z761,(R (R Z5531 u100 100) u127 127),Z761,Z761⟩,⟨(R u121 Z2112 121),Z6440,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7733 u98 98),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩,(R Z4965 u127 127)⟩,⟨⟨(R Z1124 u82 82),(R Z5633 u96 96),(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z2345,(R (R (R Z6951 u70 70) u82 82) u98 98),Z2345,Z2345⟩,Z3531,(R Z5209 u96 96)⟩,⟨⟨Z1368,(R Z5767 u127 127),Z1368,Z1368⟩,⟨(R u116 Z2649 116),(R Z7221 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3783,Z5333⟩⟩,⟨⟨⟨(R u76 (R u68 Z589 68) 76),(R (R Z5442 u96 96) u127 127),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u52 52),(R Z6154 u74 74),(R (R (R Z1844 u4 4) u40 40) u52 52),(R (R (R Z1844 u4 4) u40 40) u52 52)⟩,⟨(R u121 Z2962 121),(R (R Z7545 u82 82) u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4527⟩,⟨⟨(R u20 Z875 20),Z5582,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2193,(R Z6538 u98 98),Z2193,Z2193⟩,⟨Z3324,(R Z7799 u98 98),Z3324,Z3324⟩,(R Z4987 u96 96)⟩,⟨⟨(R u71 Z1158 71),(R Z5650 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2412,(R Z7002 u70 70),Z2412,Z2412⟩,Z3593,(R Z5242 u96 96)⟩,⟨⟨Z1407,Z5800,Z1407,Z1407⟩,⟨(R Z2745 u61 61),(R Z7272 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3840,(R Z5353 u100 100)⟩⟩,⟨⟨⟨Z653,Z5479,Z653,Z653⟩,⟨(R (R Z1949 u46 46) u54 54),Z6252,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7594,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u20 Z975 20),(R Z5600 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z2244,(R (R Z6886 u70 70) u74 74),Z2244,Z2244⟩,Z3413,Z5022⟩,⟨⟨(R u20 Z1200 20),(R (R Z5692 u100 100) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2461,(R Z7072 u74 74),Z2461,Z2461⟩,Z3671,Z5275⟩,⟨⟨Z1495,(R Z5834 u127 127),Z1495,Z1495⟩,⟨Z2821,Z7356,Z2821,Z2821⟩,(R Z4119 u127 127),Z5382⟩⟩⟩,⟨⟨⟨⟨Z267,Z5413,Z267,Z267⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5868 u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2877 u127 127),Z7440,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4359⟩,⟨⟨(R u7 Z719 7),(R Z5510 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z2070 104),Z6348,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3205 126),(R Z7689 u98 98),(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4950⟩,⟨⟨Z1077,(R Z5621 u96 96),Z1077,Z1077⟩,⟨(R u76 Z2284 76),(R Z6923 u70 70),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3472,(R Z5053 u127 127)⟩,⟨⟨(R Z1337 u74 74),Z5745,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7182 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3741,(R Z5311 u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5430 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1770,(R Z6062 u70 70),Z1770,Z1770⟩,⟨(R u121 Z2949 121),(R Z7522 u82 82),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4443 u96 96)⟩,⟨⟨Z782,(R Z5550 u127 127),Z782,Z782⟩,⟨Z2140,Z6460,Z2140,Z2140⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7738,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,Z4972⟩,⟨⟨(R (R Z1128 u70 70) u82 82),(R (R Z5637 u96 96) u127 127),(R (R Z1128 u70 70) u82 82),(R (R Z1128 u70 70) u82 82)⟩,⟨(R u126 Z2382 126),(R Z6962 u70 70),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563,Z5217⟩,⟨⟨(R Z1390 u75 75),(R Z5773 u127 127),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u116 Z2694 116),(R Z7234 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3792,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u76 (R (R Z595 u74 74) u75 75) 76),Z5454,(R u76 (R (R Z595 u74 74) u75 75) 76),(R u76 (R (R Z595 u74 74) u75 75) 76)⟩,⟨Z1888,(R (R Z6178 u75 75) u82 82),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7572,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4547⟩,⟨⟨(R u20 Z922 20),(R (R Z5587 u96 96) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2207,Z6560,Z2207,Z2207⟩,⟨Z3341,Z7839,Z3341,Z3341⟩,(R Z4992 u100 100)⟩,⟨⟨(R u71 Z1167 71),(R (R Z5662 u100 100) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2426,(R (R Z7013 u70 70) u98 98),Z2426,Z2426⟩,Z3610,(R (R Z5246 u96 96) u127 127)⟩,⟨⟨Z1424,(R Z5810 u127 127),Z1424,Z1424⟩,⟨Z2769,Z7298,Z2769,Z2769⟩,Z3861,(R Z5360 u100 100)⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),Z5484,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7601,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4723⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R Z5604 u96 96),(R (R u20 (R Z996 u4 4) 20) u52 52),(R (R u20 (R Z996 u4 4) 20) u52 52)⟩,⟨Z2250,(R (R Z6890 u70 70) u74 74),Z2250,Z2250⟩,Z3424,Z5027⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R Z5700 u100 100),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,⟨(R u104 Z2489 104),(R Z7076 u74 74),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3679,Z5279⟩,⟨⟨(R u126 Z1533 126),Z5841,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2830,Z7366,Z2830,Z2830⟩,Z4211,Z5387⟩⟩⟩,⟨⟨⟨⟨Z271,(R Z5417 u127 127),Z271,Z271⟩,⟨Z1614,(R (R Z6032 u70 70) u74 74),Z1614,Z1614⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z7491 u82 82),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R Z4375 u100 100)⟩,⟨⟨(R u71 Z733 71),(R Z5514 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R (R Z2082 u72 72) u100 100) 104),(R Z6368 u82 82),(R u104 (R (R Z2082 u72 72) u100 100) 104),(R u104 (R (R Z2082 u72 72) u100 100) 104)⟩,⟨(R u126 Z3209 126),(R Z7697 u98 98),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4956⟩,⟨⟨(R Z1097 u30 30),(R Z5625 u96 96),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6928 u70 70),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3512,(R Z5195 u96 96)⟩,⟨⟨Z1341,(R Z5752 u127 127),Z1341,Z1341⟩,⟨(R Z2634 u52 52),(R Z7198 u75 75),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3756,Z5319⟩⟩,⟨⟨⟨(R (R Z462 u2 2) u12 12),(R Z5434 u96 96),(R (R Z462 u2 2) u12 12),(R (R Z462 u2 2) u12 12)⟩,⟨Z1791,(R Z6086 u70 70),Z1791,Z1791⟩,⟨(R u121 Z2954 121),(R Z7528 u82 82),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4459 u96 96)⟩,⟨⟨(R u76 Z791 76),(R Z5565 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6492,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7755,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z5641 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2390 126),(R Z6975 u70 70),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3569,Z5231⟩,⟨⟨Z1394,Z5781,Z1394,Z1394⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z7244 u75 75),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3806,(R Z5345 u96 96)⟩⟩,⟨⟨⟨Z621,Z5464,Z621,Z621⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6212 u75 75),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u57 Z3019 57),Z7581,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4635⟩,⟨⟨Z961,(R (R Z5591 u96 96) u100 100),Z961,Z961⟩,⟨Z2236,Z6592,Z2236,Z2236⟩,Z3376,Z5012⟩,⟨⟨(R u71 Z1174 71),(R Z5668 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2438,(R (R Z7047 u74 74) u75 75),Z2438,Z2438⟩,Z3637,Z5258⟩,⟨⟨Z1447,Z5818,Z1447,Z1447⟩,⟨(R u126 Z2806 126),Z7303,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3866,Z5371⟩⟩,⟨⟨⟨(R (R Z699 u70 70) u74 74),Z5489,(R (R Z699 u70 70) u74 74),(R (R Z699 u70 70) u74 74)⟩,⟨(R u7 Z1997 7),Z6298,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7614,Z3071,Z3071⟩,(R Z4924 u96 96)⟩,⟨⟨Z1044,(R Z5609 u96 96),Z1044,Z1044⟩,⟨Z2259,(R (R Z6894 u70 70) u74 74),Z2259,Z2259⟩,Z3430,(R Z5035 u127 127)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5706 u100 100) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2507,(R (R Z7091 u74 74) u82 82),Z2507,Z2507⟩,Z3712,(R Z5291 u127 127)⟩,⟨⟨(R u126 Z1545 126),(R Z5849 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2842,(R Z7400 u82 82),Z2842,Z2842⟩,(R Z4251 u127 127),Z5395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20615 ok20615)
