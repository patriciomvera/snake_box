import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s37451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 123156108083344) (lf 1026940570868416602) (lf 123156108083344) (lf 123156108083344)) (node (lf 11732417495893935505438) (lf 1053952271081701448) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122060489244874) (lf 6493947550754970746902) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 9740205138888510980100) (lf 3326257) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589961) (lf 1116976278525345816) (lf 12416589961) (lf 12416589961)) (node (lf 1026930679425286276) (lf 1080992560946430036) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 101165807894560) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3441003) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 125351037075484) (lf 16040583343) (lf 16040583343)) (node (lf 129207314800843) (lf 6125012661583527231496) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152620) (lf 114361558171728) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143619768329) (lf 98965106884660) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091751) (lf 9150666023434607001652) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 8781325796003048243212) (lf 14430134467) (lf 14430134467)) (lf 2007221))) (node (node (node (lf 1204357) (lf 3244303) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 83568521084952) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028272) (lf 8855473093253559795784) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 7674638250666331865110) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3440961) (lf 1269899) (lf 1269899)) (node (lf 129204361715875) (lf 810742494416699420) (lf 129204361715875) (lf 129204361715875)) (node (lf 127007486189767) (lf 8855464099248444571744) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798886) (lf 891802892078989348) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 1026940568519524380) (lf 132504104607919) (lf 132504104607919)) (node (lf 5436465223) (lf 765686709349597192) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 936857580050448454) (lf 16175194343) (lf 16175194343))) (node (node (lf 720660063086346376) (lf 900825483422728199) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651826838) (lf 8043744286519220420662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907527) (lf 8781415867995595816972) (lf 65427317907527) (lf 65427317907527)) (lf 16577650871))) (node (node (node (lf 2483101701) (lf 3195163) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 8855247886883911794712) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933327044768) (lf 1035947767908483148) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14967038159) (lf 999881586957287446) (lf 14967038159) (lf 14967038159))) (node (node (lf 647185) (lf 3244363) (lf 647185) (lf 647185)) (node (lf 103915728511147) (lf 864791188308672540) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933703852103) (lf 16442523736) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273498697) (lf 891803992664358950) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 819738704125280280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282405043) (lf 837764093791649836) (lf 12282405043) (lf 12282405043)) (node (lf 14966972615) (lf 882780300735184904) (lf 14966972615) (lf 14966972615)) (lf 62129454063665)) (node (node (lf 2214830107) (lf 5637767175) (lf 2214830107) (lf 2214830107)) (node (lf 9150449853405433594008) (lf 8855401027962940342330) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 48934106603593) (lf 6051225691885624573972) (lf 48934106603593) (lf 48934106603593)) (lf 1941693))) (node (node (node (lf 13221666949) (lf 3260711) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 8265042148516679974936) (lf 15503515811) (lf 15503515811)) (node (lf 8338874188302428700867) (lf 1035945568885194836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 8781415875692177211418) (lf 1859683) (lf 1859683))) (node (node (lf 1695879) (lf 3211615) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 105558753935388) (lf 7449485359) (lf 7449485359)) (node (lf 114912455614661) (lf 7305577260705321746440) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407546245323) (lf 936845485422542896) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 84023517546404981246148614) (lf 9328754716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 1116987273641623596) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085524113) (lf 6272559594774731063308) (lf 123709085524113) (lf 123709085524113)) (lf 811059)) (node (node (lf 6375858207) (lf 125353386082388) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 8043744292016778559552) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287234073) (lf 7674638249566820237332) (lf 53332287234073) (lf 53332287234073)) (lf 17249018081)))) (node (node (node (node (lf 548869) (lf 3227913) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 1117015862219309152) (lf 1335331) (lf 1335331)) (node (lf 106115691405487) (lf 8265105225299742343240) (lf 106115691405487) (lf 106115691405487)) (node (lf 999919527894007962) (lf 720658409657204758) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 110511187370117) (lf 3522869) (lf 110511187370117) (lf 110511187370117)) (node (lf 101166211170440) (lf 8486466127796380549144) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 8412697199984778100822) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 882793493800976416) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14026940553) (lf 3260783) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446959) (lf 136347495530524) (lf 62126769446959) (lf 62126769446959)) (node (lf 1053962173398212746) (lf 7674539163777948139528) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856897103) (lf 882809986475393086) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 48930482233365) (lf 100064618446902) (lf 48930482233365) (lf 48930482233365)) (node (lf 135802102669463) (lf 100061195894838) (lf 135802102669463) (lf 135802102669463)) (node (lf 981902380672499858) (lf 7453178237092054122508) (lf 981902380672499858) (lf 981902380672499858)) (lf 8121147447))) (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 1116976278524887064) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389105) (lf 119852807913548) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 891813891356016662) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633913991695816810634) (lf 94563637493788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 127008023044291) (lf 9150666049822886068324) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 8781442903887011250214) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161207443) (lf 3473785) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1080987063388209180) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 792708308187611144) (lf 6375989323) (lf 6375989323)) (node (lf 16040943847) (lf 1071965570348023878) (lf 16040943847) (lf 16040943847))) (node (node (lf 828750302635262088) (lf 1008911876090232839) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107974297) (lf 8412697182392592056374) (lf 101717107974297) (lf 101717107974297)) (node (lf 118211661586583) (lf 855785093665898508) (lf 118211661586583) (lf 118211661586583)) (lf 206716307161192))) (node (node (node (lf 4630618117) (lf 3326235) (lf 4630618117) (lf 4630618117)) (node (lf 15369412773) (lf 8855256894083166552088) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 1035951066443415628) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 720660609754202138) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385031) (lf 3244369) (lf 385031) (lf 385031)) (node (lf 97318390243469) (lf 1008906378532012060) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 5903588682303826657288) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642341) (lf 792726998811541546) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 83571944030232) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550856883) (lf 900814489111822380) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 891787499989942280) (lf 62127843434569) (lf 62127843434569)) (lf 1657386792259289136)) (node (node (lf 2214830101) (lf 117656804573260) (lf 2214830101) (lf 2214830101)) (node (lf 1414164371814629418) (lf 7896107289032050409536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 828747003763834900) (lf 66526963769431) (lf 66526963769431)) (lf 16577847519))) (node (node (node (lf 73735) (lf 3195179) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 83568521478168) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 1008926169741606996) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181459523) (lf 8781442897289941483546) (lf 7181459523) (lf 7181459523))) (node (node (lf 1140957193) (lf 3342687) (lf 1140957193) (lf 1140957193)) (node (lf 4228243495) (lf 1053947873035026460) (lf 4228243495) (lf 4228243495)) (node (lf 936859236700815496) (lf 5903633718300100444168) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 129207851638955) (lf 104465953390654) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118207768879251) (lf 9328820252) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 8855337974269622157364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008921229322158224) (lf 7231790286609372577804) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007267)) (node (node (lf 53328528777233) (lf 136348502523988) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685107381) (lf 109956800544840) (lf 12685107381) (lf 12685107381)) (node (lf 103972048106303450790821912) (lf 101165002588180) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 17248821441)))) (node (node (node (node (lf 286731) (lf 3178765) (lf 286731) (lf 286731)) (node (lf 6644097059) (lf 1117018060974129252) (lf 6644097059) (lf 6644097059)) (node (lf 12953575599) (lf 8486484168583169130568) (lf 12953575599) (lf 12953575599)) (node (lf 745501) (lf 7674584207470803320854) (lf 745501) (lf 745501))) (node (node (lf 13490069641) (lf 3391803) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 8412697165899917639704) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 9150621006130030886998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 87967910264864) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7674638256168252833928) (lf 3408241) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 125351037141020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 7305631303900850290696) (lf 44535388921869) (lf 44535388921869)) (node (lf 110620845065368920025317422) (lf 7674737355146901635140) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 88520954929301) (lf 981884783653765174) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 963870381587464246) (lf 105015642742935) (lf 105015642742935)) (node (lf 48933972254741) (lf 738667310608580620) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791))) (node (node (node (lf 1597579) (lf 3162391) (lf 1597579) (lf 1597579)) (node (lf 10773132750418740527108) (lf 7895981166252251250712) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557171377) (lf 128649974677580) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 7305766419586253045782) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000834017453136398098442) (lf 3162439) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 900818886352863260) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 1103490769484300296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720846534) (lf 909828290939273254) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 16174686353) (lf 1080989262411497500) (lf 16174686353) (lf 16174686353)) (node (lf 7449862223) (lf 891813890416492552) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 111057654448202) (lf 16040943791) (lf 16040943791))) (node (node (lf 85232590957989897410068490) (lf 109960223162440) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136901614297241) (lf 8043645209526441345082) (lf 136901614297241) (lf 136901614297241)) (node (lf 135804116066455) (lf 5903633724897170210836) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315284664))) (node (node (node (lf 9463472261) (lf 3277089) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 864774696976515096) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 1080989262411497548) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 7453232287984164061210) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81605370723245044590002182) (lf 3277139) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 864793387331960860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 630578720528236552) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 891806190613872682) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 98966046916740) (lf 1008889888475185176) (lf 98966046916740) (lf 98966046916740)) (node (lf 12550824083) (lf 94563637755948) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 74773770731528) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1153054011731837136)) (node (node (lf 2214846487) (lf 126452897726540) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 981890277923455040) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 720657310145576980) (lf 66526426882073) (lf 66526426882073)) (lf 140753999085758))) (node (node (node (lf 1122439) (lf 3375405) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 1080947480969445400) (lf 12416508069) (lf 12416508069)) (node (lf 97926090784102505085681668) (lf 1053965465221333076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 936833391868379162) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3539301) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 981894675969933340) (lf 11879702695) (lf 11879702695)) (node (lf 114362699776136) (lf 7231799291609604079624) (lf 114362699776136) (lf 114362699776136)) (node (lf 1062978719843958954) (lf 936856486981271620) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 963853893275631750) (lf 900814492534374444) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 963869282075836468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898621072) (lf 666609716570521612) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023635)) (node (node (lf 87046201075363972919820304) (lf 1008923973335646294) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685058221) (lf 1035937872303718472) (lf 12685058221) (lf 12685058221)) (node (lf 6107586635) (lf 882786897804951572) (lf 6107586635) (lf 6107586635)) (lf 3227907)))) (node (node (node (node (lf 548899) (lf 3293453) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 1117024658043895920) (lf 15235063971) (lf 15235063971)) (node (lf 12819292335) (lf 8486529204579442917448) (lf 12819292335) (lf 12819292335)) (node (lf 696397) (lf 7231889371298733047830) (lf 696397) (lf 696397))) (node (node (lf 221195) (lf 3277119) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 8855464059666025971736) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113812943986883) (lf 8634085152666482901082) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 765702103586127908) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 11879702701) (lf 136347495596060) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 828753600028393480) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 936856481612562500) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 101715094462601) (lf 1116992772206690358) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 1035927976699134006) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 828755799320117260) (lf 52232775721031) (lf 52232775721031)) (lf 2023639))) (node (node (node (lf 7158066364012550996100) (lf 3293463) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 810731501447970840) (lf 12148056227) (lf 12148056227)) (node (lf 141300197630113) (lf 1026938369496236108) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101321423) (lf 882787996242837526) (lf 15101321423) (lf 15101321423))) (node (node (lf 94567664820362) (lf 3293511) (lf 94567664820362) (lf 94567664820362)) (node (lf 1351106279510458404) (lf 1026919677798285340) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535120453701) (lf 1103490773510832196) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 101166210678822) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46731190542357) (lf 117656804573195) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 1117024657037197340) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 1071957875511640072) (lf 16040730831) (lf 16040730831)) (node (lf 1974385) (lf 130849266532440) (lf 1974385) (lf 1974385))) (node (node (lf 119859250946186) (lf 1035937874518523976) (lf 119859250946186) (lf 119859250946186)) (node (lf 12416622745) (lf 981886979388637242) (lf 12416622745) (lf 12416622745)) (node (lf 1108003719927611542) (lf 6493929535256949604372) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105581))) (node (node (node (lf 10000375941) (lf 3309861) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14161600707) (lf 1117024657037197388) (lf 14161600707) (lf 14161600707)) (node (lf 123709957996704) (lf 828755800259641370) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695889) (lf 3277145) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1008908577555300380) (lf 1433647) (lf 1433647)) (node (lf 57730333810761) (lf 5903624711100845686792) (lf 57730333810761) (lf 57730333810761)) (node (lf 58830516477995) (lf 101166881636400) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 47832447000599) (lf 1080947482513244184) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856916) (lf 1008900880974118956) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085573321) (lf 5682263784414951669772) (lf 123709085573321) (lf 123709085573321)) (lf 1153054011731607728)) (node (node (lf 4228112411) (lf 117656804573268) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 1026926274868314176) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865737) (lf 6494019607249497178132) (lf 66526426865737) (lf 66526426865737)) (lf 2105593))) (node (node (node (lf 1122313) (lf 3211569) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 1026904284635758616) (lf 12416508041) (lf 12416508041)) (node (lf 125907571876035) (lf 1080989262411497556) (lf 125907571876035) (lf 125907571876035)) (node (lf 15772442819) (lf 828753601639006240) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436088337) (lf 3309929) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 5637767196) (lf 12819226795) (lf 12819226795)) (node (lf 99739700883462732043010058) (lf 675614716802023432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 108863999901766) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 1035922481355735084) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 1080962874132299828) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151171) (lf 6272568601973985820684) (lf 5839151171) (lf 5839151171)) (lf 1728691)) (node (node (lf 123705863905425) (lf 1053959969609433174) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356211759) (lf 981894675970031688) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 8781559987581718446100) (lf 122610245066955) (lf 122610245066955)) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 123158188531864) (lf 1053962168632688730) (lf 123158188531864) (lf 123158188531864)) (node (lf 11732417495893667069982) (lf 1080973869248577608) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122060489244826) (lf 7453178242589612261398) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 9740205143286557491204) (lf 3391797) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 8043744270026546003992) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026930679425286276) (lf 1117021358502264916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1603338648727339076) (lf 101165808025632) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651750) (lf 126450682920988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 129207314768067) (lf 6272586614173472079880) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 122058139484248) (lf 1957999) (lf 1957999))) (node (node (lf 48930482233367) (lf 963869285364187188) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015777091735) (lf 864791189650931766) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 6125012663782550487052) (lf 14430134419) (lf 14430134419)) (lf 2023543))) (node (node (node (lf 1335429) (lf 3260687) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1026904284635299864) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 52232909938767) (lf 792716003695263766) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1400971) (lf 3522881) (lf 1400971) (lf 1400971)) (node (lf 129205167055019) (lf 837764092583575580) (lf 129205167055019) (lf 129205167055019)) (node (lf 127008023060679) (lf 8855473106447699329120) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 90166933520420) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161191059) (lf 3408249) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 1035947767908483100) (lf 12953460909) (lf 12953460909)) (node (lf 6376005711) (lf 7305703361494888349704) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 936857581124190278) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828750302635278484) (lf 105562176585792) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641372183) (lf 7674638245168773726220) (lf 52232641372183) (lf 52232641372183)) (lf 2039929))) (node (node (node (lf 4630585349) (lf 3244315) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 9150395792063801491480) (lf 11611185285) (lf 11611185285)) (node (lf 9445602263833815416992) (lf 1053962166686400588) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1008928926708973774) (lf 82470352125974) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 253963) (lf 3342667) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 100060658843676) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874311) (lf 5460866824533992112136) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 999890383050309670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 83418980840614172431630340) (lf 837753102903230488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 837764094328520748) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 7674737322161552801800) (lf 16040714439) (lf 16040714439)) (lf 1657386792662138960)) (node (node (lf 15944730714125) (lf 9060384844) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8265123232001670463546) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 6125012668180596998164) (lf 66526426882133) (lf 66526426882133)) (lf 140753864851644))) (node (node (node (lf 13221798021) (lf 3309863) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 8486403077401597247512) (lf 12282355879) (lf 12282355879)) (node (lf 1613893) (lf 1053959967663112276) (lf 1613893) (lf 1613893)) (node (lf 6913040483) (lf 7453277323980437848090) (lf 6913040483) (lf 6913040483))) (node (node (lf 1695919) (lf 3244383) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 963875879145439260) (lf 3154468903) (lf 3154468903)) (node (lf 110514274869385) (lf 666607517547266056) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962059) (lf 96764003287088) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 84023517546408279848181766) (lf 5637373959) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857885867424759972) (lf 9150548925446248644652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132505178546321) (lf 6493920523659648335884) (lf 132505178546321) (lf 132505178546321)) (lf 679987)) (node (node (lf 1318945) (lf 126452897726548) (lf 1318945) (lf 1318945)) (node (lf 846779546229620890) (lf 9150548936441364922432) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 792714904183635988) (lf 66526963769369) (lf 66526963769369)) (lf 17249018049)))) (node (node (node (node (lf 155655) (lf 3260681) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 1035953267681312868) (lf 2617548835) (lf 2617548835)) (node (lf 12953575611) (lf 8855401035659521736776) (lf 12953575611) (lf 12953575611)) (node (lf 794715) (lf 720658410730946582) (lf 794715) (lf 794715))) (node (node (lf 13490004101) (lf 3359031) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275464) (lf 8634040080386325397528) (lf 101166882275464) (lf 101166882275464)) (node (lf 47834058006599) (lf 8486484176279750525014) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 882793494874718240) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 62126769446957) (lf 117653516222492) (lf 62126769446957) (lf 62126769446957)) (node (lf 8634058124478159274122) (lf 693629115311538184) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856897071) (lf 891817185730150462) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 48929945329673) (lf 100064618512438) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642841255) (lf 981884780365316150) (lf 105015642841255) (lf 105015642841255)) (node (lf 5704933445) (lf 7674539165976971395084) (lf 5704933445) (lf 5704933445)) (lf 7986798647))) (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 6641602569237720039448) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691389089) (lf 123151745450060) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393488019486) (lf 101165136805910) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633913990596238000266) (lf 963864884028997660) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127008023109831) (lf 9150666050922397696102) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 855785095410728998) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 12013756563) (lf 3506553) (lf 12013756563) (lf 12013756563)) (node (lf 132503030833297) (lf 1117015860944044060) (lf 132503030833297) (lf 132503030833297)) (node (lf 7449731147) (lf 8781442887394336833544) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 999907975907491910) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1269787) (lf 1008911876090232843) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 8634058111277509328950) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068487) (lf 936849886958714892) (lf 135804653068487) (lf 135804653068487)) (lf 206716307161176))) (node (node (node (lf 2483200005) (lf 3178785) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 9150404799263056248856) (lf 15369281669) (lf 15369281669)) (node (lf 5570601027) (lf 1080987063388209228) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 8781388854094412939290) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3260753) (lf 385055) (lf 385055)) (node (lf 103915728511117) (lf 1026920777309929500) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259986953) (lf 6493884492663606050824) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 792726999885283370) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 83572884127876) (lf 83571944095768) (lf 83572884127876) (lf 83572884127876)) (node (lf 12282388643) (lf 8265042159511796252716) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 936823495189987336) (lf 62127843418185) (lf 62127843418185)) (lf 132507191877809)) (node (node (lf 2214830093) (lf 119856096297036) (lf 2214830093) (lf 2214830093)) (node (lf 1414164371814629402) (lf 8412616123096857378880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348761) (lf 7674539170375017906196) (lf 53332287348761) (lf 53332287348761)) (lf 16577847487))) (node (node (node (lf 188423) (lf 3244331) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 981868287690899480) (lf 127005875364007) (lf 127005875364007)) (node (lf 55531042054213) (lf 1035947767908483156) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 882790195266093082) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731789) (lf 3391845) (lf 2214731789) (lf 2214731789)) (node (lf 7449468967) (lf 1080969471201902620) (lf 7449468967) (lf 7449468967)) (node (lf 936859236700815496) (lf 6272568599774962565128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1071986469458690250) (lf 999903583229689918) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 118209782161559) (lf 117656804573212) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424645268) (lf 9150485879449511854132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1080978823360086160) (lf 7305577262904345001996) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007251)) (node (node (lf 53330676293657) (lf 136348770959444) (lf 53330676293657) (lf 53330676293657)) (node (lf 12685107373) (lf 963880277192048712) (lf 12685107373) (lf 12685107373)) (node (lf 103972048137830297584074776) (lf 855765298966937620) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162371)))) (node (node (node (node (lf 548875) (lf 3195149) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 1080990363466727526) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 8855419050058031251528) (lf 105015911309487) (lf 105015911309487)) (node (lf 794709) (lf 828753600967917590) (lf 794709) (lf 794709))) (node (node (lf 13490135177) (lf 3440955) (lf 13490135177) (lf 13490135177)) (node (lf 58827831894059) (lf 8486484142194890063896) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821732469624815622) (lf 9150666042126304673878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 828753601907441700) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1204243) (lf 3441009) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 126450682986524) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336231399437) (lf 720650713075810312) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503521126143666798638) (lf 891820484265033796) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84122774184073) (lf 1026920779659116598) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 981884780365381686) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704818709) (lf 738667311682322444) (lf 5704818709) (lf 5704818709)) (lf 16712130775))) (node (node (node (lf 1335443) (lf 3211543) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 8486276976612030644248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115557171361) (lf 131948912214092) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101321435) (lf 855766398478565398) (lf 15101321435) (lf 15101321435))) (node (node (lf 774698310208405636) (lf 3211591) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055131661) (lf 98961147199516) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486466157489772093574) (lf 134699301928968) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846502) (lf 936849888703545382) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 1053968763756265500) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027448523) (lf 936849886690279432) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 114356189331536) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 963880280480464968) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 102260219150394) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951430) (lf 6051207677487115059220) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708437688))) (node (node (node (lf 10000343173) (lf 3326241) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7896071238244798824472) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161584323) (lf 1117018059967332428) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7674593216869081333786) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1187979) (lf 3391829) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 102259682131996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 8781280757807751200776) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860028488) (lf 891806191687614506) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 98966248267908) (lf 1026904286984699928) (lf 98966248267908) (lf 98966248267908)) (node (lf 6863008549520194945170) (lf 1008900880974053420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 1071931485487562760) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 1153054011731837104)) (node (node (lf 4228128799) (lf 126450682920971) (lf 4228128799) (lf 4228128799)) (node (lf 103916399583387) (lf 1008911876090331200) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287332425) (lf 720657311219318804) (lf 53332287332425) (lf 53332287332425)) (lf 140753998954686))) (node (node (node (lf 1237127) (lf 3440941) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 963853888913047576) (lf 11208532105) (lf 11208532105)) (node (lf 97926681079912863791333380) (lf 1117015860944044116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772475619) (lf 8781587012478017601562) (lf 15772475619) (lf 15772475619))) (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1008916274136809500) (lf 12819243183) (lf 12819243183)) (node (lf 1663051) (lf 7305586267904576503816) (lf 1663051) (lf 1663051)) (node (lf 1071985919098699946) (lf 107764488273988) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7896026202252887867526) (lf 94567060308012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 1026919677798547508) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 8191020978444014092300) (lf 1728595) (lf 1728595)) (lf 2023603)) (node (node (lf 87046201075363972919787536) (lf 1008923973604081750) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1564735) (lf 1080973869248512072) (lf 1564735) (lf 1564735)) (node (lf 6107586587) (lf 891794095985967124) (lf 6107586587) (lf 6107586587)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 774702701744455704) (lf 11476983971) (lf 11476983971)) (node (lf 864796144299327662) (lf 8855464086054305038408) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 696349) (lf 7674611229068567592982) (lf 696349) (lf 696349))) (node (node (lf 352267) (lf 3309887) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 9150611964845915668504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118210990497987) (lf 8855446081551400173658) (lf 118210990497987) (lf 118210990497987)) (node (lf 61029942616103) (lf 792723700276658212) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 132503030849709) (lf 981902372551442460) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436448781) (lf 747672310840082440) (lf 5436448781) (lf 5436448781)) (node (lf 16175194347) (lf 107759119564868) (lf 16175194347) (lf 16175194347))) (node (node (lf 88520954912905) (lf 864793392365174842) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 1053942375477051446) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 7674611223571009454092) (lf 52232775720983) (lf 52232775720983)) (lf 2023607))) (node (node (node (lf 1089541) (lf 3326231) (lf 1089541) (lf 1089541)) (node (lf 15369281699) (lf 7896017195049270280216) (lf 15369281699) (lf 15369281699)) (node (lf 7121298999747529801888) (lf 1080981565829988428) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 122610245099727) (lf 891795195497594902) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 94567463469188) (lf 3342663) (lf 94567463469188) (lf 94567463469188)) (node (lf 1351104630041640972) (lf 1035926877187244060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933166964805) (lf 134703328460868) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 1071957877524906022) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 83571943637016) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187619) (lf 810742496564248620) (lf 3557187619) (lf 3557187619)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (lf 62129856913489)) (node (node (lf 981886983751221386) (lf 1053952273028038728) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953526425) (lf 1008908577555513402) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553853078) (lf 828744804740546580) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105533))) (node (node (node (lf 11074117765) (lf 3162407) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 900803493458673688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235342531) (lf 981902372551442516) (lf 15235342531) (lf 15235342531)) (node (lf 140752589668512) (lf 7453250302382673575962) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1433739) (lf 3342681) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 1026922976333217820) (lf 3288719403) (lf 3288719403)) (node (lf 48933703852041) (lf 6493920521460625080328) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545429098570) (lf 882802289893998640) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 47832447049751) (lf 1116976279532273688) (lf 47832447049751) (lf 47832447049751)) (node (lf 169328347742228) (lf 1026915279752036396) (lf 169328347742228) (lf 169328347742228)) (node (lf 132505178595529) (lf 5903624713299868942348) (lf 132505178595529) (lf 132505178595529)) (lf 1153054011597390000)) (node (node (lf 6375596059) (lf 117657073008724) (lf 6375596059) (lf 6375596059)) (node (lf 102816351084699) (lf 1053947873035190336) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 828755799856988180) (lf 48933972287513) (lf 48933972287513)) (lf 2105585))) (node (node (node (lf 40133852209157) (lf 3244337) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416589989) (lf 1035911484024717336) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 1053968763756265556) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442787) (lf 7674593220167616217120) (lf 15772442787) (lf 15772442787))) (node (node (lf 5436219409) (lf 3342697) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 117653516156956) (lf 16040452267) (lf 16040452267)) (node (lf 99740291179273090748661770) (lf 8781325793804024987656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177957) (lf 108864000032838) (lf 16175177957) (lf 16175177957))) (node (node (lf 18143619768341) (lf 1116987274648551468) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015777091763) (lf 1116991671688134708) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151123) (lf 6493929530858903093260) (lf 5839151123) (lf 5839151123)) (lf 1108019663920054450)) (node (node (lf 123708011454617) (lf 1080981567373705302) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356211743) (lf 1008916274136907848) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 8781587009179482718228) (lf 122610245066907) (lf 122610245066907)) (lf 3326211))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 123158188531856) (lf 1053962168901124186) (lf 123158188531856) (lf 123158188531856)) (node (lf 11732412989545260630046) (lf 1117002666804412488) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122060489179290) (lf 7674539171474529533974) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 9740205143287027277830) (lf 3424565) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166882275492) (lf 8265105198911463276568) (lf 101166882275492) (lf 101166882275492)) (node (lf 125357547602052) (lf 1117024657037197396) (lf 125357547602052) (lf 125357547602052)) (node (lf 1603338648727339044) (lf 855771896036704288) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10805715081) (lf 3162479) (lf 10805715081) (lf 10805715081)) (node (lf 1450033) (lf 128649974611996) (lf 1450033) (lf 1450033)) (node (lf 981897982089117834) (lf 6493947543058389352456) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 12348883032) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 48929945346057) (lf 1035926879402246196) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569923) (lf 6272586616372495335436) (lf 14698569923) (lf 14698569923)) (lf 8121147495))) (node (node (node (lf 1597573) (lf 3293455) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1035911484024258584) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 9150666034429723279432) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 8781442895090918227990) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1663115) (lf 3547567) (lf 1663115) (lf 1663115)) (node (lf 6862972516324592599178) (lf 900814488306286620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211393151171) (lf 8855473108646722584676) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143526567) (lf 828755801064947750) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10403111059) (lf 3424633) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 1026943867054456860) (lf 11879686289) (lf 11879686289)) (node (lf 7449747535) (lf 7674638242969750470664) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 999907975236354118) (lf 16175194319) (lf 16175194319))) (node (node (lf 828746454143238280) (lf 105562176651328) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 9150548930943806783542) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976631495) (lf 792710506137124876) (lf 122609976631495) (lf 122609976631495)) (lf 66528440295513))) (node (node (node (lf 1409392645) (lf 3277083) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 819738700702728216) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 1080983764853276748) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 999881587628425238) (lf 1843297) (lf 1843297))) (node (node (lf 385035) (lf 3178833) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 100061195714588) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453641) (lf 5534653800828964536328) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454243913) (lf 91266445148198) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516071190675) (lf 864774695634010119) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 8043618180232095678508) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 891787498916200456) (lf 16040845519) (lf 16040845519)) (lf 1657386792662138928)) (node (node (lf 1946378261) (lf 5637767179) (lf 1946378261) (lf 1946378261)) (node (lf 34638576115755) (lf 8412697184591615311930) (lf 34638576115755) (lf 34638576115755)) (node (lf 48934106603545) (lf 6272586620770541846548) (lf 48934106603545) (lf 48934106603545)) (lf 17248936127))) (node (node (node (lf 7231862348606289805445) (lf 3326247) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8855337958876459368472) (lf 15503581351) (lf 15503581351)) (node (lf 55530505150531) (lf 1080981565829988436) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181475939) (lf 7674638252865355120666) (lf 7181475939) (lf 7181475939))) (node (node (lf 927837190414745734) (lf 3277151) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228243499) (lf 1008911876090232860) (lf 4228243499) (lf 4228243499)) (node (lf 114912455614601) (lf 666607518621007880) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411962027) (lf 1071953475720118320) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 84023517546408279781031942) (lf 9060384796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424759956) (lf 8265123224305089069100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353681) (lf 828743704692031500) (lf 132506252353681) (lf 132506252353681)) (lf 1666396739890462770)) (node (node (lf 18143888220177) (lf 126450682986507) (lf 18143888220177) (lf 18143888220177)) (node (lf 855786745484361882) (lf 8412697187890150195264) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426767385) (lf 8781442893991406600212) (lf 66526426767385) (lf 66526426767385)) (lf 17248952545)))) (node (node (node (node (lf 548871) (lf 3293449) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 1053967666190827620) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372719) (lf 9150548940839411433544) (lf 106115691372719) (lf 106115691372719)) (node (lf 745557) (lf 6272631657866327261206) (lf 745557) (lf 745557))) (node (node (lf 10268844169) (lf 3522871) (lf 10268844169) (lf 10268844169)) (node (lf 101166882259080) (lf 8855401009271242670104) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630687899719) (lf 8634058128869695373398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260036) (lf 891800693055733792) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 62125695672337) (lf 119852807913500) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388921925) (lf 8781343808202534502408) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 891817186803892286) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 48930482233353) (lf 963870384875814966) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642841239) (lf 1026920777310109750) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385285) (lf 8781343810401557757964) (lf 5973385285) (lf 5973385285)) (lf 7986667575))) (node (node (node (lf 1204363) (lf 3227925) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7379472332187444281368) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 125351037141068) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913148743045081579550) (lf 999900282413105174) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000833945388945089052676) (lf 3260741) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695749628042) (lf 1026915279751708700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7896134315035445444742) (lf 134702523547656) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 882806693175001126) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 12953460881) (lf 1035953265466703900) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 855785093397463048) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 1071965570348154950) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85231410240267290920763402) (lf 109960223096904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 8634103147273783115830) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976533143) (lf 101164465717260) (lf 122609976533143) (lf 122609976533143)) (lf 206716307046488))) (node (node (node (lf 4630683653) (lf 3211553) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 837753099212242968) (lf 125906229436549) (lf 125906229436549)) (node (lf 5033746499) (lf 1117015860944044108) (lf 5033746499) (lf 5033746499)) (node (lf 6510288977) (lf 6494001596149522546714) (lf 6510288977) (lf 6510288977))) (node (node (lf 647199) (lf 3293521) (lf 647199) (lf 647199)) (node (lf 130304007577741) (lf 1053942375476805660) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933703852101) (lf 7305541231908302716936) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 101166478983210) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 98966248267922) (lf 963853892201398296) (lf 98966248267922) (lf 98966248267922)) (node (lf 12282388627) (lf 8486403088396713525292) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 936823496263729160) (lf 62128917192781) (lf 62128917192781)) (lf 132507057660081)) (node (node (lf 1946329101) (lf 123154362794060) (lf 1946329101) (lf 1946329101)) (node (lf 1414162721943142426) (lf 8855337980866691924032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526426882121) (lf 693635712381304852) (lf 66526426882121) (lf 66526426882121)) (lf 16040845503))) (node (node (node (lf 319495) (lf 3260715) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1008889885857775640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55530236715013) (lf 1080983764853276756) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772459235) (lf 882790196339834906) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288473613) (lf 3424613) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 109956263641116) (lf 7449600047) (lf 7449600047)) (node (lf 110514207752328) (lf 6493929528659879837704) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458690218) (lf 104465953521726) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 118209782145171) (lf 126452897726492) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499191) (lf 98961684267060) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670224) (lf 7453151215494289850380) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2007219)) (node (node (lf 87045020344130017658339344) (lf 981902375571374166) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559221) (lf 1008916274136842312) (lf 12953559221) (lf 12953559221)) (node (lf 103972048137830297449857048) (lf 7305793440084505690132) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 3244301) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 8855446071655795523656) (lf 12819325111) (lf 12819325111)) (node (lf 794701) (lf 747680007421476886) (lf 794701) (lf 794701))) (node (node (lf 7379382255801213173892) (lf 3162431) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90067113590792198824411146) (lf 8634058094784834912280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 8412724223781565628506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1099008066820014244) (lf 828755800930730020) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 128649974677532) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5167996941) (lf 720650714149552136) (lf 5167996941) (lf 5167996941)) (node (lf 13503521126143398363182) (lf 891820485338775620) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 88520954929289) (lf 1035927978913873974) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 1008906378532257846) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544182333624451366932) (lf 828753600296828940) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16712130743))) (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 9150359763266782461976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115557105825) (lf 136347495596108) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025162959) (lf 855766399552307222) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 79174300680324) (lf 3227975) (lf 79174300680324) (lf 79174300680324)) (node (lf 24741897609229) (lf 98961684070428) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486466157489704943750) (lf 1103463281961631756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1071983720075411622) (lf 101166210547750) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855301943827497320592) (lf 1080990361923141660) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448519) (lf 101164197281800) (lf 14027448519) (lf 14027448519)) (node (lf 16040911023) (lf 1071971067906162768) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 1008916274136809479) (lf 102264984453258) (lf 102264984453258)) (node (lf 106115288703129) (lf 1080966172667117626) (lf 106115288703129) (lf 106115288703129)) (node (lf 999917328870719638) (lf 6124994653782087483412) (lf 999917328870719638) (lf 999917328870719638)) (lf 140754200461496))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 8043645190834743672856) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235326147) (lf 1080990361923141708) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 8781397861293667696666) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1187975) (lf 3178841) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 102260219002908) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 5534689829625983565832) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 936842186887659562) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 1035911486239457304) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 963864884029325356) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 999873891047030792) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1085498367919390896)) (node (node (lf 6375612447) (lf 131950455947340) (lf 6375612447) (lf 6375612447)) (node (lf 105015911276715) (lf 963875879145603136) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 828753600833699860) (lf 66526963769429) (lf 66526963769429)) (lf 140753462083774))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 981868287690965016) (lf 12416589991) (lf 12416589991)) (node (lf 97926681115941660810297348) (lf 1035953265466703956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007363) (lf 84669375381530) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3457383) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 1080973869248479260) (lf 16040468655) (lf 16040468655)) (node (lf 58829174317131) (lf 7453160220494521352200) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177963) (lf 107764488405060) (lf 16175177963) (lf 16175177963))) (node (node (lf 963870386017198214) (lf 94567060373548) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11437512784544503578662) (lf 1035926877187506228) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839167571) (lf 666609717644263436) (lf 5839167571) (lf 5839167571)) (lf 1859795)) (node (node (lf 87046201075363972785569808) (lf 1026938371845161046) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 35738356244535) (lf 1117002666804346952) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107521051) (lf 891794097059708948) (lf 6107521051) (lf 6107521051)) (lf 3260675)))) (node (node (node (node (lf 1106053) (lf 3162383) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 900803493189877784) (lf 12013854883) (lf 12013854883)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 630813) (lf 765694405930991638) (lf 630813) (lf 630813))) (node (node (lf 614411) (lf 3350935) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 9150620972045170425880) (lf 129204361732267) (lf 129204361732267)) (node (lf 127007083520195) (lf 8486529214475047567450) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273252903) (lf 792723701350400036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 12953460911) (lf 1026938369496236060) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 6494019600652427411464) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 1071964470836396100) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 101715631349909) (lf 102263641767994) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 1080963973643927606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 765688908372852748) (lf 48934106488855) (lf 48934106488855)) (lf 16577781975))) (node (node (node (lf 872488965) (lf 3490073) (lf 872488965) (lf 872488965)) (node (lf 99517413499043) (lf 8412526029114077249560) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545776) (lf 1008926169741606988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070935) (lf 891795196571336726) (lf 14967070935) (lf 14967070935))) (node (node (lf 253969) (lf 3162443) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 1080962874132037660) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 57729259987013) (lf 134703462678598) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 882796792335859750) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801187861) (lf 774702707851493400) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 819749695819005996) (lf 3557187603) (lf 3557187603)) (node (lf 14966972619) (lf 7674728314962298044424) (lf 14966972619) (lf 14966972619)) (lf 62129856913457)) (node (node (lf 18143888236565) (lf 1080973870792310856) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711688377) (lf 1026922976333430842) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 7674521155976508391444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007277))) (node (node (node (lf 13221601413) (lf 3211559) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 900803493995544600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161633475) (lf 1008923970718318676) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 7674611231267590848538) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1695883) (lf 3178845) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 900825483422728220) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874249) (lf 828743704423596040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1630363545429098538) (lf 891809489148756016) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 84022336846697872777953286) (lf 98965106622492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517816152213) (lf 1053936877918912556) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353743) (lf 6051198665889813790732) (lf 132506252353743) (lf 132506252353743)) (lf 974947)) (node (node (lf 4228112407) (lf 123154362794068) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221098) (lf 1080969471202066496) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 66526426865689) (lf 7674611227969055965204) (lf 66526426865689) (lf 66526426865689)) (lf 2105569))) (node (node (node (lf 9739988966106397196292) (lf 3260721) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879620745) (lf 1053925882802634776) (lf 11879620745) (lf 11879620745)) (node (lf 125357748953282) (lf 1080990361923141716) (lf 125357748953282) (lf 125357748953282)) (node (lf 8634112179769926238370) (lf 747685504979615776) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9731940489) (lf 3359083) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 119852807847964) (lf 12819226791) (lf 12819226791)) (node (lf 99740291233317385788735498) (lf 5903651732698609958920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177901) (lf 1071965575314260038) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 900818890580885556) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8855401024664405458996) (lf 101717107957927) (lf 101717107957927)) (node (lf 102157552558725185994768402) (lf 7453160222693544607756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2040053)) (node (node (lf 123708011454609) (lf 1117010364392734806) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576148527) (lf 1026930672914825288) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 81370840498196) (lf 122610245001371) (lf 122610245001371)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 1008911880453030032) (lf 1117015861950873696) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691405495) (lf 8043744296414825070664) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410617757850) (lf 828750302432985110) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 10268778629) (lf 3473717) (lf 10268778629) (lf 10268778629)) (node (lf 96768164659336) (lf 8412679151501408124952) (lf 96768164659336) (lf 96768164659336)) (node (lf 125357748953220) (lf 8265123247394833252438) (lf 125357748953220) (lf 125357748953220)) (node (lf 1603336999258325028) (lf 855771897110446112) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 11879456905) (lf 3244399) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 131948912148508) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053955576127045770) (lf 7305604282303086018568) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856929871) (lf 130854232637544) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143619751945) (lf 1116991672695062580) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 8043681236124437119030) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569875) (lf 828747003226963980) (lf 14698569875) (lf 14698569875)) (lf 8121147479))) (node (node (node (lf 1204359) (lf 3326223) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1080947480969052184) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 117653516222540) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393756520478) (lf 855785094336987158) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 1155085) (lf 3178821) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 94563100622876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007486173379) (lf 9150621013826612281444) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 828759099599880230) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 1053965465221333020) (lf 16174686381) (lf 16174686381)) (node (lf 5302214727) (lf 792708307113869320) (lf 5302214727) (lf 5302214727)) (node (lf 16175194287) (lf 108858631192646) (lf 16175194287) (lf 16175194287))) (node (node (lf 828750302635278472) (lf 981890277923356679) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639157) (lf 8265123229802647207990) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 792710507210866700) (lf 122609976631447) (lf 122609976631447)) (lf 1693419988264484952))) (node (node (node (lf 2483134469) (lf 3293467) (lf 2483134469) (lf 2483134469)) (node (lf 12148056197) (lf 7896026202248525037592) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 1026943867054456908) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 828750302701420570) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 647179) (lf 3211601) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 963870381587218460) (lf 95119232770189) (lf 95119232770189)) (node (lf 57730333745223) (lf 5682227753418909384712) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 828759099868315690) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 99516071190661) (lf 900803497418096664) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 8633913990591875072044) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 8191246156226359771144) (lf 1712209) (lf 1712209)) (lf 1657386792661942320)) (node (node (lf 18143888187405) (lf 9328820300) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 900825484228100160) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 6493947549655459119124) (lf 53332287348809) (lf 53332287348809)) (lf 17248805055))) (node (node (node (lf 1105927) (lf 3162411) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 9150485864056349065240) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 1117010363385823316) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 792718202718519322) (lf 7181492323) (lf 7181492323))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 1026926274868150300) (lf 7449468971) (lf 7449468971)) (node (lf 114912455598217) (lf 5682272789415183171592) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 891817192172601406) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 100615582834835) (lf 5637373963) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 900818887158333492) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898670280) (lf 7010429357724455305228) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2023669)) (node (node (lf 35736342732825) (lf 131950455947348) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559227) (lf 8634058116775067467840) (lf 12953559227) (lf 12953559227)) (node (lf 103971162662587912732344344) (lf 891813891221798932) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248952513)))) (node (node (node (node (lf 155659) (lf 3326217) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1080989263955099748) (lf 2886000675) (lf 2886000675)) (node (lf 12953575607) (lf 8265123239698251857992) (lf 12953575607) (lf 12953575607)) (node (lf 745549) (lf 6493992586751244533782) (lf 745549) (lf 745549))) (node (node (lf 110511187435657) (lf 3359035) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 9150548914451132366872) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 891800694129475616) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 123151745450012) (lf 62126769446929) (lf 62126769446929)) (node (lf 5436448843) (lf 828750301493461000) (lf 5436448843) (lf 5436448843)) (node (lf 13503521126143666995246) (lf 104460584681534) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573015638421438472) (lf 981884783385329718) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 100617327796375) (lf 1053942375476985910) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973385237) (lf 828750301761896460) (lf 5973385237) (lf 5973385237)) (lf 2040055))) (node (node (node (lf 1335435) (lf 3277077) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 774702704428941336) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197744817) (lf 126450682986572) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025195735) (lf 101165136936982) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1053936877918584860) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 1103489669972656136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 1053967664244621340) (lf 16174817457) (lf 16174817457)) (node (lf 7449731143) (lf 882806691161735176) (lf 7449731143) (lf 7449731143)) (node (lf 16040943823) (lf 999910174259609674) (lf 16040943823) (lf 16040943823))) (node (node (lf 85232590831888008332066826) (lf 109956800512007) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068439) (lf 76972793987084) (lf 135804653068439) (lf 135804653068439)) (lf 140754200477940))) (node (node (node (lf 4630814725) (lf 3244321) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7896044216647034552344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 1035953265466703948) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 828753601236353050) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 647215) (lf 3342673) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 1080963973643681820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 7674476113383164837896) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642313) (lf 882798991359115306) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 810731505810817156) (lf 981868290710913048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550824099) (lf 8855337969871575646252) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192777) (lf 999873890375893000) (lf 62128917192777) (lf 62128917192777)) (lf 141303419117745)) (node (node (lf 2214846491) (lf 125353386082380) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 105558754033728) (lf 105016045559979) (lf 105016045559979)) (node (lf 48934106505241) (lf 828750302298767380) (lf 48934106505241) (lf 48934106505241)) (lf 140753999085790))) (node (node (node (lf 581639) (lf 3309867) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 1026904284635693080) (lf 11879637157) (lf 11879637157)) (node (lf 55531042086981) (lf 1035951066443415636) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 936833390794637338) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3457381) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 109956800512028) (lf 11879702699) (lf 11879702699)) (node (lf 114362699792520) (lf 828744803935240200) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071986469458493610) (lf 891820490707484740) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 819738705199775878) (lf 136348502523932) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 30239992635415) (lf 1008905279020564532) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609906933904) (lf 7674512144379207122956) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023651)) (node (node (lf 87046200935750735069642768) (lf 981902375839809622) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559213) (lf 1026930672914759752) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 882786896731209748) (lf 1794139) (lf 1794139)) (lf 3195139)))) (node (node (node (node (lf 548883) (lf 3260685) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 1080992562489983082) (lf 12013838499) (lf 12013838499)) (node (lf 12819325103) (lf 9150593976835685220424) (lf 12819325103) (lf 12819325103)) (node (lf 794653) (lf 6494019608349008805910) (lf 794653) (lf 794653))) (node (node (lf 106507) (lf 3244351) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 9150593950447406153752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 8486511200076538052698) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 765702102512386084) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333661712) (lf 131948912214044) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436448837) (lf 738665111585325064) (lf 5436448837) (lf 5436448837)) (node (lf 13503516619794991923246) (lf 936856480538820676) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715631349911) (lf 1080963975187660854) (lf 101715631349911) (lf 101715631349911)) (node (lf 135801968320663) (lf 1026920777310175286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 6494019602851450667020) (lf 1761367) (lf 1761367)) (lf 2023655))) (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 7379508360984463310872) (lf 11611185315) (lf 11611185315)) (node (lf 106115288670369) (lf 981902372551442508) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321431) (lf 7674728322658879438870) (lf 15101321431) (lf 15101321431))) (node (node (lf 774698310208405636) (lf 3260743) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941055082509) (lf 1008905279020367900) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 134702523793446) (lf 1646665) (lf 1646665)) (node (lf 1108012517094375590) (lf 999900283486847014) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 29139004497941) (lf 9328361479) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 1117021358502264860) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 101164197412872) (lf 14966989007) (lf 14966989007)) (node (lf 8855513644349823500462) (lf 122052770775128) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119857170497674) (lf 1026930675263766600) (lf 119857170497674) (lf 119857170497674)) (node (lf 136902151184565) (lf 963872580610719802) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553951382) (lf 6272568606372032331796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105589))) (node (node (node (lf 13221568645) (lf 3227941) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 8855301930079440338968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624729795) (lf 1117019159478976588) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668560) (lf 6494019610548032061466) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1433745) (lf 3227993) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 981886979388424220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729259970569) (lf 5682263782215928414216) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030076604459) (lf 93465468403754) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 30238650343447) (lf 1053925884748972056) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856932) (lf 981879282807242796) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553901350691461164236816) (lf 5534689831825006821388) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9445818464107209818288)) (node (node (lf 2080595991) (lf 136348502523980) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276699) (lf 981890277923520576) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 747678907909849108) (lf 53332287332377) (lf 53332287332377)) (lf 135255903944894))) (node (node (node (lf 1630343) (lf 3178801) (lf 1630343) (lf 1630343)) (node (lf 11879637129) (lf 1008889885857841176) (lf 11879637129) (lf 11879637129)) (node (lf 97926681115943860034904068) (lf 1053967664244621396) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007331) (lf 1071941381092212762) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 3228009) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 1117002666804314140) (lf 11745452199) (lf 11745452199)) (node (lf 58829979639883) (lf 7674521149379438624776) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 936857586492899398) (lf 15906726117) (lf 15906726117))) (node (node (lf 963870385950048390) (lf 963864887317676076) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11437512784544503578646) (lf 1053941275965423668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411)) (lf 1859763)) (node (node (lf 106113677861009) (lf 1035945571099918422) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356244511) (lf 963880277192114248) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 7674755343157132083220) (lf 52232909840411) (lf 52232909840411)) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3211535) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 83567984214040) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 8634112164368642523208) (lf 35738356162593) (lf 35738356162593)) (node (lf 12839366270349736509468) (lf 7231916392896497319958) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 1155211) (lf 3375425) (lf 1155211) (lf 1155211)) (node (lf 129205167038635) (lf 9150666008041444212760) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211393167559) (lf 8634112174264247173210) (lf 118211393167559) (lf 118211393167559)) (node (lf 61029808136231) (lf 101166076461092) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 16174686383) (lf 1080981565829988380) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 7674611221371986198536) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 909835983359918150) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715631349897) (lf 963872583899070522) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 1116992771199762486) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641470535) (lf 765688909446594572) (lf 52232641470535) (lf 52232641470535)) (lf 16577781943))) (node (node (node (lf 1409359877) (lf 3162395) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436579) (lf 8486313005409049673752) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 1026940568519524428) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14967070927) (lf 936831191771381782) (lf 14967070927) (lf 14967070927))) (node (node (lf 385041) (lf 3195211) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 1116991671687872540) (lf 97318390292645) (lf 97318390292645)) (node (lf 40136939708425) (lf 134703462809670) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 891803991590617126) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 810731504870522904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 8043600165833586163756) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 882780299661443080) (lf 16040714443) (lf 16040714443)) (lf 62129856716849)) (node (node (lf 18143888236557) (lf 1117002667811340360) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 1080966172667183162) (lf 16711622809) (lf 16711622809)) (node (lf 53332287348821) (lf 675621313871790100) (lf 53332287348821) (lf 53332287348821)) (lf 2007229))) (node (node (node (lf 11074183301) (lf 3227943) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 7896107267041817853976) (lf 12282290339) (lf 12282290339)) (node (lf 15235375299) (lf 1026938369496236116) (lf 15235375299) (lf 15235375299)) (node (lf 140752589553824) (lf 765696604954247194) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 1433735) (lf 3162463) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 105558217064476) (lf 4228259887) (lf 4228259887)) (node (lf 57730333745161) (lf 7231790284410349322248) (lf 57730333745161) (lf 57730333745161)) (node (lf 1630361895557480490) (lf 891809490222497840) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 84023517438318590189256710) (lf 9060319260) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 1080958476085788716) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 6124985642184786214924) (lf 132506252353737) (lf 132506252353737)) (lf 974899)) (node (node (lf 6375596055) (lf 123154631229524) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844221082) (lf 1116998268757901376) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 66526963769417) (lf 8781415872393642328084) (lf 66526963769417) (lf 66526963769417)) (lf 2105537))) (node (node (node (lf 79791760533807327459983364) (lf 3309873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416491657) (lf 1080947480969510936) (lf 12416491657) (lf 12416491657)) (node (lf 109964384813188) (lf 1117019159478976596) (lf 109964384813188) (lf 109964384813188)) (node (lf 1876069) (lf 747685506053357600) (lf 1876069) (lf 1876069))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 123151745384476) (lf 16040452263) (lf 16040452263)) (node (lf 129206509461699) (lf 6051225685288554807304) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906676909) (lf 114361558040656) (lf 15906676909) (lf 15906676909))) (node (node (lf 48929945346069) (lf 98965375254580) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107957911) (lf 8412697181293080428596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 7674521151578461880332) (lf 14698602707) (lf 14698602707)) (lf 2007269)) (node (node (lf 105563922038928) (lf 1117010364661170262) (lf 105563922038928) (lf 105563922038928)) (node (lf 96111964126363120197550110) (lf 1035937872303784008) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 120410684874907) (lf 6272586621870053474326) (lf 120410684874907) (lf 120410684874907)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p37451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201404080071fb5425e19580e4a01f042c10048b581a2403c0af482181a22074410892f123e201445a807f0012123a847c0d1103a2084497891f100a22d4847848e8a170294285509580ea0bc4072509389a21542042c085212340d40f9508f8012020256ec41f15b942361b88fe8a1170dc48185089807a02ba843c80910d54216079852720e1420628f8069089a4202841c06921031314248507f81e614b434e9070a0fb23142a94827904e034283dc0d1103a24bc4028080a0f301a40c0815ea0ef1b5c27e50758c963da2839c809119141c626587f380d21fca82ec81d01a13f6e7ed825692674174068491d926624743b2506780d2419a837c3c707fd41b6404887aa0d703c4834c0690109419e020807ca0cb060407882dd1fd1418e034804309ae01fa830c41f0629417e32585549fd301a480d88e710c6095400a80071fd1406e034880d1072406a806d00d04b541764118899921622627f6c0d11fda07ca82dc83510853fc600d80d11fe21fba437c8e710dd41660ec809920b122ae48f88aa9177227445d505987fe06b444d884791ce211a3fcc7f901a1207e40f80d0a0af0f1c7f9c0d11fe606b27b4c0d10aaa3da440e5055807e01a407881bd00fe20ac09f5053a0961092828c06901d202ac03f904f9012205214ac09b0529224649988908593233c44e881a8167027c08082c9016541360fd865ea09724944504fd381a23f4c03f5049906a21aa492c9271249209641280d091a724cc4694fa186720d62433c8671f420c42823c26f0735411633190438d7e3d42415c82b1262201a820c53901c940fe182828a9fbf03f47ef503d80e60e0c0b7503b81a23fc44345039925e219a81bc91f10bd40d64278809923e2022815c06d205540ce0c081eca06301ac068900f02c940be1ab8fc39f861ea2816c869202e0c4a7cac0531f2940ae01f807c9f8b3f143d448139262204a7eacfd5062502de04f80b68167016c059501f813601b4107901f052e2174814c93110d14036806885e816f040c05b500980da407a42dc1cf037e034405687f9903a24bc4084509814a14cc28447ed90b6218c3f687f9100a22e48045027904203423f9c0d1103a20843f687f3100a22d4804d0090101409606884911042408e48f88b4a043218c47388b8a03f083c12b501d889a168c24b501b80fa00140ae50199026405e4988878a02b0294809c53301c9404680780d0a017402c0684835923e20d2807c835201b247c410500b90463e440ae487f8ff221fa804c0090921401e04f80b6922b027c48a4831925e20c2802c06b008203c40c0900380fa40060688fd39fa62012422c90b10893ffe27084809ffb3e8c1884ffb813e02d27f2cfe510b53fe60eb815c9fef24bc42d484192622102458c92f11613fd60688ff390823fc6498881e9fdf212c0f74fed9fa6212a0dcc0a103713fae08e816e906f20dc48588609fd3057403e8fe790623f9649788049fc721347f0c93110553f660518fd89fbf027c02880b69f0f02947c34fdd8ff2218a47fc93311fd3f6e43180d10ff220927ecc2f9055106ee05081ba9faf083c12a41bb824a06ea7eac0d110ee3f4e497881c922b016405947ff8ffe24527e8c24918a93f3e05081ba9f9b150432b488d8fb61c843e84803900622327e5c21d043e1dea447c16b073d2216442888e9f930ce47e3c7ab1f8b0d647e1c923110724cc4414fbf8f023efa3fec9250ffa22842104fc1821a08127dfc34106c90eb63ca877d0fc60eb43d84fbd9f1600e244fc42306ee227c445c93511153eee19b83589f73024c2774fb782b20dda7dac12d107b04ac3bd4801900220f2442c93512411ebe3be87ae8667249c442432186660c840724fb3806600d433e4fb184460bec1534faf85f20a923f5c2f7054d15c6238801b114e24bc3f545678ace03642b84fad804200d423f4fab87be0f8c051821505f20a9a162c215058a0a927d4c5ad0b4a04ba7b3c4571ecd3166052853b08ae142a62ac78107660fb41b14c4f989e314e62986bd0d92315a629cc590d7e3152627cc5318a21b0c6274fa79f4e352c2618d448f6b1f843da4fa79f3235342638d429f4b0c4c7d1c85b1f4324bc43b4895925e22527cfc7df1f3b0fbc3e14f9b81b208027ccc4d9098235227cbc077095e1e742564f9580e204140cd80949f2722dc7c8c90b106d3e3e1f4834306c53e3606e80e100713e2e10b82190ef516d63ce85b500ee14ec2574f8980ee14ec2564f878a7a142a7c2c105032a07fa7c1c54501c93e0609185889eff1dbc3ba85b69efb14dc3214f7b8fc61ed27bcc7910f653dde08281950401237e49788de9eeb06447b9c11d02953dc63be878f0f613dbe32985370add3db608583349ed715444588f69925e231211ec145047a00e27b3c0a50a7614122ddc5bb0ee216d27b2c6550f853d8e32887c29ec31e0412486949ebf1fa43e14f57814a11447ab4f5d8a6a01dc270844f095d3d6e038853509ca12ba7acc0710212139c04a4f578a661412126c53509ca12b211fc24d047e00e27aac2fb05513d4e10d82a49ea31ea43428f4f924623ae49988ea9e9b1de43b883af04ce0e7a7a5c6ad1e793d262ac856101c93d1e3c385d10f553d1609681b69e871e243d54f418f561d7c1ab4f3f86161d221e4c33f07ea0f2279ec21b05ee09b279dc30b0571) (ReplayFast.packedGroup 6 0x1f3a8acc4290835455e00e8ffa9fdf20c47f751558cda1a328a9c6f522a31c6c377510385c6083c04d806d204e209481b886f22051d3e03980e48e9b1d3c3a687c2a29f0b9c813514d821615a42b5874d1ec9452e2f781b0a293149447d514785e642ea842c20d052e421411951458296054c0908362a287193c2a85141888e123a89fc71d01c944f608e8176a1b701cc86d513b8d2e12ba89cc813109944de86b8482a26b095c00c8490a2670db412d513185ba1a6c39e87109f070c047c1512f8a8216b4259512d8cda1bc2895c82d102944a641b825aa24f1bd437851258a8212b286fc809105a20d486f807ea247146405651218a6a12b288fc64f03dd44760af8f910fe9446e29a8568a233194c1025117832e07fa88ac4df20d13e9616e869b0e7a3e9412b511382be20c441451118b460592887c8fb1fdd41f647d907ca21b16440a050f3a1e6106a885c141221320bc3fa5107889e12d2882c20f1fee40e4881c25505360db4880c3c3083543fe2cb90fd8d2e12d287dc3c3035943e67c5824ea1ef2024040509381e6136c84950f5885607fa879c3010f9d43c62238490a1df1e643e750ed8cc63d42875c30105a7150c07242cf85a61f0416750e985b640b414b50e7918a1542872c033024e0d9412750e3860203927fcc8311ff143861e1841d0835219e04d82b1041a219a86fc1410b82057a86bc45508a61dea85fc1db11f5428e03e8fe71ff1424e39f85250aa53dc63ec8f70a1131f743cc86370f9d421642b886aa10704342b4507f874205c283cc05f029d41de0c08ff8816b016405a43a18f420e6a1ccc3990ee60e82832c25b20c34084248462383c2188a7fec06d1ff90216034808490cf0b6c4334fdb80da3f6a806c06d2019216e075885aa0bf014c0a7505d813a421282ac2dd20fd1fb603787eca00b074480245b58b6a16da11ec1470479217e036885ea0a303d4849501f8a46417a80ec2df20c13e6604e9076926b027485149318a6218b2497c5292039249e08b9054923f025c828491b80ee42fa48bc1d120f1243e0e89064921b1484841490b812e4222482c2e3203d240e26d8f98810301a4040407d80d201f2041c069010501fe034807e835b02640d6425580da0952057c097015d0a5e04d8296835f02640d741b1813206c2249c06f0925124603784908157025c05544fb813a13ea247c06f091d125e0378496892b01bc24a425980da096212ec06d04b9096e036825a82cb01ac0b2415f80d6057a0b0c06b02c1058e035816282bb01ac0ae44f9813a13e2056c097015902c604b80b08537026c14d44fd813a13f214cc09b053123f60cb90c091db249c47647f1923e1fc247bc91f11ed235e48f88d690af247c42b482d923e20b247dc92f20b922f64978904914b24bc45e48a3914a228a444c8a5111121d6452887491f3245c48148f5922e23d2477c91711dd1d9649a876491d324d447e489d913a243a473c89d11f5239644e88e891b7227446d48cf913a233a457c89d115d2376473890c91b3239c47c485991ce21622bec90b0af9234648588e49153242c46c4851921621423f7c9310fdd215649888a88ff724c442a476592361d9230fc8dd0c3d15f6468857c80371fec00d47f78fee006a3fac7f500351fc63f8801a8fdf1fbc00d50a180da42827fcc11b00d63fe27d8c1cf21ad3ebe0518fb08fd7028c3f547b581463eba3bec77d0f693de63be8f78858b028c1624f7b8efa3dea126c07704993dbe0868f6e8a0b029428240bb813e02ea347c77f0d1d0d9e3c0836686d31e041b44f4b80ea3d2a283c0a50a0d09b603a826c855b028c15642a581460a92153c0a3054d0aa605182a89ea7028c7a942ab81460aaa257c077095d05d6039817482ef01cc0bb409580e2025205cc09f017105ce039817282e301cc0b8468d8efe1a3234ac77f0d291a463bf86908d271dfc34943658f020d921b5c78106d50d8e3c083628f671df43d947b18efa1ec27a2c0a11e8906de05081b6836b02840da44b180ee12c2259c077096512b603b84ac9f1f1e047c74f8988ae3e2279ec0751e7943763ee87c2a1b70c04820486790ce0a5a86cc18d03dd05be039819702dd3fae03981911fd5435e04c8117037a06b2042c64f09b6021286ac6790071434e08e90d180e605ba867c0591ff540ae079902aa19b01cc0ca816ea02f0b7c80b50cb80e606640b7501781ee107c1884869a02e21a27bec6531ef9432602880fd1ff502d604f80ff0169188e3118165126720e443184048c47188c4998404896b01dc25a50c7906a225a837c71b1faf1f6c3ea489b821a15aa431c8e711351106174806d03b241bc2208fd6908f211c431485f85d207641e38fd7080a110642f891f112d10ee22087bb0875230e44e88c2a18b204441fc92f107d3ff67eb82911ff9430e05090baa18301d41c2816ea07700dc2424f59a0760a6a7aac0a31ea9208e02b8f5884af01b412b40d19046034285fc10f217b14d407250bb821e42e629b80e4a16f00d424250b5863a0392859c31f01c920be485882ea1631cfc2a950af883e07b2856c55f0eb542ae04d9030a15322c440250a7908222ca852c3af073523ce48e88f2a147113483b500da01a0342850c2e31fad427e087909aa13b22cc45fc931117d426e05182ef01c9426608580e4903b01a4068881d125e)) (q (ReplayFast.packedGroup 6 0x45408d8d58853320ac0a041ad832e1de43b985b7035a0a623e3c12b1f9d0a662158637040906b63bc8773032e16dc2dc819d033e05e42cb842b06da034c06b80e7021a03fc085841b0c7a1f1c3e683c307aa0f5c1a8834f199606b414c8d571af233146bf8d8105b6336c39f8525100a22f438986d50dae31646be429980ee2d3c02282991c3633dc71f8e0505b60acc0e1891f015613544088e372072113c6dc803900c6384214cc04500ee0a6470e8ceb1bfe136c0e19161123e386415b844f1bb2383214cc04505b60acc667829910d621bc404881900fa02ac0e18ce6999f0acc36a8c59199e33ec36b8cf4999f011403e88071026242c05585110386380a5a7cdbf1b6e36f466a84db05b60acc01e807f100a40e46dc82951b66083c1388db4835b165c0d68ccf012e2d3c6ee8dcb1bf60b6c15981d70236057c45a88330a5640a46698df6969f025c66b8dc51bbe075c08d82e1169d335e04b82db056633fc6e68cd709b600f403f8805101a203c81c887f119e36e46928dc104e2370a67fc1d70236057c45a88330a4a147c8148df919a70a6436a8c58999f35846bb8d591ade026c16d81d702362d3e29288b4835b165c08a81ad169e36846cd8d8505c2149404c81d711692d3e08a809b05b62d3c0eb815f116a3e444058cdb199e14946694cdb807e01f25a7c2db198e362c6c6803f00fa1cfc2928805117a1c4c36a86d718b236220d6c59706da2d3c66d81ad1a06343416d82b30e7e40b46dc829519fe083c1388d00916b01ac45a41ad822a070c0eb81ad20b6057a66dc045022a347c6828d08969f011408a859719b62d3c7378ed51a0b070c0eb82b3035a43140554b4f9a0a39cc72e8b4f05c20acc107902b210e0a52682c0451b8d2d3e7298e731cba09b413882b30eb239c425182cf0e7a137c5a74cdb808a045403e8805101a203c81c883110fe233c0af80cb03ae336c6928d0504e234747258db91cc1349668e8e610566083c14a4d1d8e7e424c189851105663d9c72d4d059caa424c2888f671ca1336e73b8e5f0e7e0acc1894ccb99b6332c0348d7b1dca388c7648da51dc2399c29282e7022a026c0e181d71fe5332e6828ccb1a4a33b46958d1d0132070c08b81d700d614941738ff29af700fc6d184db00fe201441f8d7b1b2e395c70b81c3022e075c0d64da3807e368c7108e651b8f04540e181d721be210c0d64d7b80ee40e46e38e2505ce35ec6dc8e211c02383c2278dd980c600e26e3c8bd106240e408a815f019603340eb8e691b8e0a6c38b820f0d2e09b47264dc78daa1b5c62c8e629b73083415a829499b7336c6f18db91bc2358c6f28dd91b8e01a426d8097007a149417381d71fa548b6916834308360c0431b922f8fba1f3a916c3c10f261f843d74e1f8cea1e7c3bd4e019af636e470f8e0103864582434c2db062221a414a522b85b608341588296a45314bc34c8490a03340641895227824a05da90cc53b243140460e8901102c548961ec82f90835488e1ec87b4a443198c342521f877a3dea90ec24106c5054e2bf8602829b054c010814ca4371bd43e1521988ae12ba243c6fb0eb511f623e8025090d485e228847e911322241ab521586860f8a909c3b506d548460b585bd8f4216f2907c3ed04920daa906c7e90cad482e3f287c2a413024c0d452078eea1a3c346806308a611fa902c3ed0f85480e1a083669f430fb41b2489391260ccc7d052018f4205ac1ce51ff8cda1baa8fec7a102d616da8fdc09309e147e63f3832f088547de42a88c6a3eb248c3d551f38ce219bc01c50978ee2180218dc31b212d47c61f587c2a3df1c9c072504b8f0e1eac4f2d04b0845274e4f289d2a3db0c0439b49e58c3227928f5c3f3084547a614f86eca3cf0ce41e651e5842a0a9a8f1c09d013647728f0c3230879477e29b856501c9477633286dea3b714fc39b51d98f321f5a8ebc06d1172408c7ee90270022095a8eac09d0a5623ea8e9c09f01fe0392479c8f30d41474608191cf80ba3fea88cc10d2231473640988b2a397113426591c98922471e8548080a38b043485c51c380d6168c4978f9302c947060e380aa87ff0b7c20f83fea37f010c07984d7010146f633986eaa3770b7c20f882510c60ffa8dcc043097e12448dbd0a900fd3b6e25f84c91db546d617a874b0a721cda866c125219946ce05086390c6603948d8c027036d18ee31d91af8afe18028d6c125036946ae2fd8f44a3531cec34c8710a34f02ac89c81eea34b04ac1a181b4a34705c48d0c3af02ed467e0ee837102b946762bf862f0c01466e0d490d0a333047c0da5125889e16b4892519781de012428c80aea25b1bdc8965195836a06e40968600a3270ac410690e8a3230174803518f885a081a8c6c0b30511462e0208080a1ab19ec86a5189806a048409184b5230f1a8c354877aa30b083c17183c7053621ac81b83712141460e08e85ad02e146063cd87cea2ff18dc32b517d885a07fa8bdc17903fd45e622d84590ef545de45d848ea2eb042c0ff505781360b9482b4f5981360b941e38f58a2e73f9412b4439a1ae11fa21ac439086a1f0a8b8c535095d0b361669006a2df0db48685049a0920a6a8b6c7250f9d45ae1a08362a2d3150425a51678a4623ea8b2c653040d458e3cc87dd0c6e1f4a8b0c03d09a214648afc07f22bb413c056515b8e5e) (q (ReplayFast.packedGroup 6 0x3552245c48b12ed4a264e789c308d22782943d28724ce1ebc503807113ba17649449285251734fc25e8d50a513499c3d78a0713ba176494384b70056007423f84cb097e3c6a943d2670f5e281c03b8071250a27742ec8d451e264a0626b8f269e47248c4418fba9bdb37b426d84dd1e4d37b679084df1e45337e038807719be338425b8df309aa4a0c6f64def8b82252a66fc4b719be12fc264802b003a11fc6f74cdf80e24a0425d8cdf250b12dc941c02b003a11fa940c07119c549e62fe910ca4db060c2ce894ca4cf191493c87af24ce49b425b80712496352a93fc66b0d1d49f63ba876f0b71216e04c885aa4f70ba48465279a4ce12dc03b927924f6137c9258f20a4f712dc07080d500ee15a47915279899212dc26580e101aa499c2b48f328d73220c1ad46b58d721dbc35a5277a4ee137c2648efaa4ef3be42658f04a4eb12dc925526b8026125a895c1c72255499e93584dd09b6499c03b8f26a4e720c40ae5271830236fa937c79d248949ae3d7926b24db177c2e989e8a4d7499c03880771a8949a61059238a4cf131426184c100e23542932c02b003a1bec24049658f2e25926dec44d09f133f60eb8dbc9993220c1ab4cc7998e33240e18cfc998f071c0de8cc6a25702b48958140a4c71bd428351c98032001c8e452618df61a3292fc04300fe11cc42a88069b9f01cc0388dcea4bb2014458848ea39b4734056525ba0ce201412988faa4b301dc03884eea373111c8dc525780ee01c46a9869f1a8949568368312a4a7174c4a54e1580ea01cc0388d1b1c2a060473e47af8f1e1eba927d24f00e601c4928cd35030633ba6e7cdcf24a23374039807102f633ba928c0731b9e493e0388d0e9b9f373c0c081871b75373e6e7817d1c0d493612e883702c9492e07080d50ad13a1e1b88e8692cb01dc03a87210d7125764ae8964a49301d40398341073d491e4a886131295491603b8075248719ac35b524180ea01cc2078398a47f202c45b84c5247b123c004807ea4771b9c37486b087ff074c1ff523985ba3f6a3f6c7ed04ad227e0eb81d9113d48de15682a7069248d61f583dea467111c25d848ea463082c916c2eb04ad48162a890f7a1ee23228e5c05101fa02528e3c51f0a1a13e423888ab118145ce2a184aea2db19cc37951518fb645b2886c4510a0943163cd87d0a16f1fc443582968bf717ec7e7481988162062843c5f70361416e0f082ed080940b60eb811b02c940ae03581df10493fce2c08fd388be1dea7dbc19102e13e762fe8f668eb30b8c12e47558eaa1ee43ac4ed5825216a40bb4bb583ba05925b9c69f061b027436b820f1fb6095c4828865061a22743884acf93ca1eb255ccb7315722efc30c8bb495732ae48b18789082a2b3c55c878922c6105430d8b9c988b195c6808f4896e70f0c5b98ab90f0615fc31b8c4502a531b629f86e308be141a622c637187746b42db4b7396e6183c3068c3296e731b430c8c4495731e1c6328619187528f60d583ca944728f455c8a2302762c4255cc137027a29e251eca3d157204e45b949659276252c09e893e92bb3b544ae813b12c93b5609c8137130139de0398171005a0392739c92311d61a0a738c7211cdf1e5c3e74e698f421dea733c7e91f3939962358e638cca1a0a730c7a10b6d38163cd840f1c09397e23486cd0d053976347868d00c6485a72dc7a10b65395e38286670db5395623c847b0071394e1dc80930349394601090b69bbf346475684bf1d5d244e7528eb10dae3aea476c8ed12251e463c88dde9c9b19943428889911223c2725c241059d38fe120836a9c6f45cc040488d8f2e2232712c3f30fa138861f683629b330adc6cc4e1d83f6110a4b0c9611c3a18744e34e1d8c3625864b4861912c1380637a8e009b93373c6e481bf1ac9386e37a86ee9c33187430889ca9c2f14ac708c71511ba2092707c6650d09383605280a10c6618123c6c78d1f6d38163ef87d29c07149c8e54e01814a028c8a848038f12200a6ffc7df03f63782401c3770f56200c4964dfb84fa110a6fcc7812409377605280a11bb9379601e807f209e242a3c9c7930f61378631b865a9bbf1f8c3d847b38f261eca6eec57f0c7a18226e6cfe702b9372e11082230ef5371e04d82db10493716293844d092e427427e4dc38a56113434f84969b831a7c24a4dbd823622d26dbc1530a1536d604e852911f536ce17481e1204d368e0c281629b43191c3154d9b82020b0c8034d9787b206d26c6cef309a23bfa6c5c5430965362617782bf042a0a926c2c0550129308636686c91841306e36186c70d7e306a6c0cf391d8a1a7c7934d7f9e9e1ea26bec7dd0cad35ee24d80389a0301cc6804d79998a039405083e2939f35e44d6846b139d35e62378467136d34ae288850d1ad134963a28d1f8ffe24a268ec9e51e852eae5cd860d17552eb63318667175934368db848e9a1335c40c28d569a0b14143794d038bd6236c4074d0180ee16ea67fc5430f9d33ee08680ff1add33de29084c5238e125267ac6d7232533ae01e85110159339e2fb84f899b71ab413641ad835a1dcc215836d245a0db40d687730856081c06b841b06860db41e087af8fb21eba66bd0730aa5334e82780aa999f01348864ccb8dae1c4a662c0a305f203925a7c5910bcd0a6626a8591053201fa415c12b07ae206631e8fce9023) (ReplayFast.packedGroup 6 0x5ec0988cb900e201dc0398d45034237ba65cc07100ee01cc67986531a8e166c6a24cb380e201dc6a285c70b9a1ebc5034caf8d3a0b7407b91d7092e004c00c9238995b12dc94449c993b2119c4e44b7386e2243a4bbc80500f925b6370850692730adc05743d186da40321b9c8d30b290dbe14883c886bf0b0469884d51ddd0b0626484bb1a5d08a63c387aa80cf0f44039896d06de132c2648e43096e08a4160896d12ee49d41b784bf099613241b98cbb0c42340478d8dfd1dc6348c1af80671eca0604748437380ea3b121b7c96d00ee01d41b78ebf09be3b021b7c96d00ee01cc1b78e3b09be38f21b7c2c112da01dc1b78edd09be3b7a1b7c22912da25dc93a8621096e01dc1b78185030237cc65e8e8d06be24e47b2436f85ba25b4079822903be25dc93a86211a023fa41b9836f16e6137c2cd894d077e0ee44fe8fc513052dce25b80771be632f41af87dd0f8624e6691865080cf14b403381df0b4624e44f8c0f305ba23ec45a8805000a01f24bbc97912db01dc038897724ea08a403b807112da3514659862113e20d7c25b8d51097a2dcc69f496d845218844f8835f096e25b49468b739a4643724b6c07700e225b44fbc4c709a634ea1afc7bb06be196a4f8c07700e227da160c07700e20b044f889f799c2338c2638ce493e30b044f884cb099237f24f8c0771be6137c6fa42c184520b041e8807713e249dc3dd8621096e038406a835f0cb615a24f8c7bb0c42340425b80e101aa01dc039807116e60d7c32d856f0e9627dc6a28cf31a22166c32489f093ef01d403b86b50c4234040398071195a33e468d92570b4627da656c0710b32131c4f886491a292dce03b807112ef34c469a84c71a6d0b0611486211a0212dc07080d500ee01cc03882c112ee25e46988cef1a6a32b425d874d1a5e15bc6918f65034e49b4687497980ee49da4bbc07712ee25e426484c51dfd25e677c84db1ded0b061e8822905821edc25b80e101aa1d342b546518ca23c4c26f8f148ca3135494042c1896e01dc160928d195e10c465e84d5197110c625f84cb09923c6a160c621096e0b0432d924b07a301dc03883d1120610c468b8d428863131c2648d4c87a30f444bc8d1687a301dc0388fa71aa10b0607080d5033a10dc103914d0cad08a69338cdf250e08a416084c5099613241e88f33096e12fc2648cbb0996194403b8f1b1a461f0c6a9927701be035403a8073086209ec7518e911d8a390c02080f10302074403e880510163fdc42881ef16e60cd43a58f390d3e48c25b9c3eb059646646d781bf1ce90f4611482c10992131466f92870ca235241e88eff06be197a1e8ccdf250e08a41608d49099212fc32880df00ea01cc6a9865b16e63a247798e391d7a3b6c078818103a2243c16e908d06da3c24213841b0f9a0f441e78f1d1cd63b3c297869f01323a3e1078fda96e7337c94382290ca20b042648d491aa6196c26580df00ee01d403992771d223b147218ee301e206040e8890f05ba42341b68f0f084e106c31987cd079e3d5c79c8ed71e6214bc5b94d538ca60d7c7814d49896e12fc2648cbb0ca2352465f4cbba51a32ea6a4c4c9099612fc25b87c31a463c6a65fc4c912f3132c2628f32858308a403b8ded250e08a44bc8651096e01dc03a80730ca632fc77c8e3b1d7e3a3465e80f10302074479384d71e26348c3e182c11dba0b748468f0b0f9a1d4c35a8f290d361cf450942c180ee10c413d8ea1008201dc03a8ebf01be035403e8805100e3fdc3fd82c1066a1d2c7948d298d3648c2160c20b055e0b041198ed10d8234861719008997f08a403b92770452137c26a928712f2194c32884b700ee01cc7478e3d1e2a32fc07881d11a42348c3e18d491e1a34a43198f571e3d352603980771c7a07440c080f100ea49ec7604d2980ea01dc76080df084e106c3e683cf1e5a3b4c29586d72205348e07080d524ca15aa690c07300ee38f40e8818101e201d476080e101aa0db44878edf0ad601dc0398e3d00ea3b043a58f2d05d63fa24bcc0771a41194603b89791a2e1944690cf2509be3caa68bc0771bd925e626284cb09923cdc3288f32845301dc03882291f4e352403b80711f4e354403b80711f4e13046a6435f833a009c00e835f029125de03b80711a6234d42608d3284534a1c4bb807700e601c43288653045234c46778d351a1e069c927926d0f26256c2ec894a84534a1c66f897724ce12dc03b8071005600741148979098e134c4c2c47f1a7525e6114928512d921e63fd887892db01dc038848b9a9212ec6a0422980ee01c46a2928b00e2035425b80e10ad632c4668802b003a12046a886511a520d7c32980711a2603ac0398cf903a2009c00e8229055e0fac8cc81491a1605e40df91a7008e091468b422980ea01c468d80771a8a1a743288d290ca6344c075809700e633e40e8848b1a461d2c35a8d5304f625e44c282eb0a5e345c1148fda891701d40388d1b00ee351434e87c101d6025c0398cf903a2037c014830505ba1d4c24582b31a420a9415383d30e32342c0df896c89171ce403389791faa49bc2454d2980e232cc03b8d45096e1f0c6a89265097a34fa658c0d522ad32be03b8071196632c425d8cae9a4701dc0388d291a46131c6935291830607440f9528f9f863eea946c02b003a1dfc241497780e201dc6a38d4f098e)))) (q (q (ReplayFast.packedGroup 6 0x4ace3b88602a3cf14cc29f875085ab0fac3ed91e723e2105c3b5860307b20b54958caff255e2be430a8b0ea55f185c30e8c2a95ff1864309861b15fd4ab602d8ffaa5572c64954c61d18692b865e7861d15c14a9e618861d162947fe2af865685ab02948ff85070056039418d856505aa474c8fb52a58a66195a951c2670d6d4a862c381b30c054a7e2998506a53b1afc3d4529b88de331a94cc4150f361f4a94bc4570a76141a787cf0f0fa54a563cc877aa4af035c06c9256a38f0fbc8e346b98d721eaa5b4c6c90d9a2da257ac6c90d9a2bd2949c3ab073134761fa8d1ca51b1f648c749bb80ce26ea945c035004a053a944c0331f9d4a1e2c08038a0a7414c3d552858fca195a940c16b0b7549de13386b4a4db105493652758fba39ba937c7df0f9d49b63cd87d6a4cf1e5c35d526588be11443465257855a00dc28552538eea1dbc2d9524f873a492e09281b6922323fc4888742a47f17242ef8bf68d731ae4491522d9f021dea907c03906a248162c1877a997f1e3c8a84903997e240a8ffd1510fb647222dec58302da16f283ec0fb20f936366c68d34a3ef1f9432e51e78fb61f4c8e4c7670f853b3e76781a6a38f0c8c16b4f239e463d0a808c06b202125f6033897ca3872bdc3648af4a383091434751b180ce26c28d4c21b05ee0ab28d3c0d7055a00cc0da518f8f1e1f4a8c4c11f02a146062e985d50b7e30328b0c5c914e5455e07a9204a29b03ac8d3505783b2415a7acc1d91eb1021607a8084a1cb04748724e3981ea38e268dc53f1a35331e35f8cc6a27b03d491f512b8892471a6d9c06d1b65436607890d89b43148c6d04cf781ea33da891c1df2385444e29791a8a207150c8c44e3b813e38ea670c6f919c132f6085918e9273045c65e4651808e24e2218c4310ca1421e0ed90869b8314bc6e04c218d7e3082856c0ef2245407e17990989bc31f746f0501d808a4702804c7e521593fce07791609f8b03e480f4faf81ee40727ccc52b1f3124d6293893492630784498492f80de24ba493c187124d247e01e891e9a47147c6914ccd808a333266dc2ff19b53e9e0818ffa9ed30ecc90742cd82060b32485c0e912153c2e3ef8f0a9e130d0c7844f538dee47fa162c2f905891e4e3f087929ce31f6c7384f318dca3eba796c2f71ea53ca634f87ec9e3f026404d91e69e3b151478ac2fb01c93c3e3b983dc9e1b0d241cd4f0b881e4312784c3e907b92086410800300263432777c7770d6d3b7e33686f70d1d3b7607987ec9db71de41cf4ed386860fa41ef4ed1888e124a767c175227a06a2760c10301713afe15890169d7b14fc17d86e70e6d1fb68e487ec8eb3083c3ac4ea18f3215fc31e85b29d1318f40a94e738fba1f4a735c05f02a12bf6306861b0c322bf2653ca21143a17645144a6b994e183430c8a6a994f29d43088a2094e32a64538846f14fd1b1636586c50d9e329a71ec66b0d6132fe65f8fa69bdb0f8c15f8faa920732fc6a689031aa132fe65f8dec98471e842d6839e98371af436586c91845306660e8c1b1831334e01e8cd28bf704b42fd4e3b80e203f47c14e3989b6193c2aa4df5906e058a6f9c053023a064c0a54def954e2ab42378aa89aa71dec86b8d498cee00e26a3c44f2241348e224850d09f1346e3738db68fd7086c3f54cd381d2334c03e481987b20be41c1812502ee106c7e7857f10321e642d94d17809e133c34084729a2b460420d4d11824a40f2685c0251fe60d040a74cf1842609b2670c29f05a1337e3a08f688b97133428c804901de148422385cb246622cc8118855119211c42eb85508b97133428c804901de17142e5847123ee1542668c5c50b9617446394cc78f0a198c73987a8930b1a7c916406780ce26140398cc7099212fc9428e38998f01cc03884b719f212ec9418cf09963205442b8232940f180c28549c98bfa06da162c3cf058925e60e880f71169254614a886f1b8d119e1b692248583037c06a83bb066904c62cb891680cf4a1403384311309019e4c28467097613040388067250a34f2033c06708ce05fc4c2859d058204c44a889790ca634044b583bf13fa1764670861113d925e63d78cdf0ba61764503495180ee01cc4a685bb0ca62542098c17f0b3a04c403b807300e206844a685bb12a218bc65891b112f12546929895092f301c4663893a88cf019c09884b700e601c44bc89c903424a0c4a58d3f08ce25224e4c071130a27246a584b9250a34fa4e4c4b701c20354033898512f227242b44cb38fb61f0a4e4c11501aa01c4013801d0c8a194c6808d4f03be14b42d18d07107623944b586250bde06dc68581c31ff633424bcc0710582261403384b701aa05e40bd8d13250a34fc25c8d4b12f2081c3298d011a9e168c4e449799966492a160c07112f2261494282c11a69341e0ef85a302bd2616942898500ee19424a7c611129d33ce30c894899cb0c2c2124cb383f60ecc4ae498580ee01c40338cb3130a3512666c1c701d602b24c2c4b7199a00ac00e807700e216444c24ccd80e201dc0398cf302fe33846728cb119993396038807700e633cc08a91b11a0e075c8898cbc99c301dc03989d90b7618bc3d78cdf93ba177c4f44cb380e201dc25b8cb31a86351426692831a7532f602281c3028132ee416884299730114075912a9967019c038807700e633cc6598cb91a22) (ReplayFast.packedGroup 6 0x170c2ee8a8289d312142744bc78b0a141a545c01d005601c403b848509d929f653e85c30bba2a2a53ac5d114fd29465ea85d114a1173e53a85d118b517062e785c10bb617146064b63990a2a7c2e28c9294b32f8c2e28a5894e717642f28a7294632d8c2e185dd14612d8e5aa85d1145d29f663185d114f92d865e385cd17a9299e3ce86b28b9f319c54085cf1809170653385c1151d126e24d84ee946b2d845b185c514694c7686885b89cbf199472f497180ce25c28c8c10323212e0622784b096d715742b28d788d972e043658b6aa637199436d4cab8516361414246c18d8232aa98cc3b323f137e63f487011bf14c5e3068b8b8c322e2a443ce71111a221c20b91de910f39c4390888d0c721d5420b8886a62b1e0438090dca6274c0c1b153118c6e39c28bfc40b22c521d63ee917e857b21d415e530f917e231a986c4170e4e1f4294cc41725320f72985c46309d9416608b9058a61318545c4475f8ebe1a12983c79d0ef6352633a8d489aff35fc01c4aff8fce2bfa982c4150f361e425d0c7870f122e82981c239048e00e2980c79f04ce19d424e86b6a5ff0eec8fc4f3b85921542478c6c911e23cea3fec6c90ff94bf63ed87211ce21d4c8a387509c1f383c3d6495185b6254297dc0fb0e7e0b847ea4b5d8f122d7297cc52b09f14bde19885630ea93d3e3d38e0f9e9e383a542c5dd0b862a1297ac46f08d62fca6a9c0d111a218923c8c3491aa63c321dec3bd0f214bce4768e62a5e3182c3098b56a5df199436e48f190ea383a1d8c3b10f6121d643a88f09c9b0cdc1168e4ca5db190424f85baa5d714f432142d380ee0b4a974cb9714f2056462f4c71a2f212d2621cc4318e117862f08c04a5cf1e5c3e852e58b024a52971c2490d214b862c0877aa5bf3f8445952dd9caa1a323a2c30b0e8911ee23d869091eb14f428346a1925223d435052db8e4a156c3a852d9842a4a7296bc66b0d214b5637d927ea5a71bec34a52d1804600dc23f4c2b80ae0a1a3c5c78b18554b3e5f4861517f548fe1258694a303270c30a89dc8ffb0c2c3fe4c099812174a60bc5d50bb217745304b998f121e145cc4c098bae176c60b45d3952e299c2e98a80928f019c4a345c79812460491f85c6a5970d3c1ee4c09a59e302496552cf98ba31cc2e68bfa9813170c2ec8c08a59b12b435a52cb982e170464745c798ce171c60252c982e20e62963c53d23fd4b161ef83e101460d3a95ac0a101460f82954c0d90c850d3e1a7835100712e163c4878717094a9e205843ea53b0bbc153529b84961a4294cc2fb0fa12e8e3c3878917453cc61ee8f310ef53f8e0a08fe303dd49963ef840b0fa532ce3bf86fb196547fe2288506a3eb1e7c133866b0d6547c635b86b316cb150c2564b5396ca183c5a951e7869210541ef4cc988be1a323ecc7d923cd22267a889230ec233223afc75f1111310e30a860b1885463e37e91f0a08b0c7c141504384ee1ad26bfc79f0cee1dea6a9c7eb07b931361f183df05f20a9a623cf4f0f4d19c6338823b0d1d2cae3ce877a9613311c58486151655311e30e861718992f4e5928b6f8c2a185c5804ae596de2f4c30e8ae496df185430b8ade964b311c30e8b24956f1e7c6a94ab395662dbc30e8ab69567185430b8ab2997f1bec9324bcf8c1e2be25bbcb890c1e2e4a3fec7fd0f5124063078bce85ab0b545bb8900993331ac3078c2e9203240416a8c2a99070d241f24c699afe398a615cc690c1e182c6154c69985218546344c3d91ba22e25cdc60d0c263262480c2d512022dde284928496bb0cdc48e91f4960b099c95a490185aa1e2e30686190c2630f216ac2d50f721ef437e86fb160a39c494c8cbf0f1624045548ab516222c4c5628b19045a1994821478b96ba2ddc63b8c7b1736320c116878b2089240648092a91ce230b430e8b51185e2e243c5822d0cca3d443668be923fe4aba59bc61d16a12cce5b6861d15692c1616a86fb0f7a1ee47388cbf231e186c5978b05166e4a6c599518f85aa1ee43de8cbf0c364a748c792a72587186458452a78f724a6473892a70cca08b430c8b0320862b0a953c6fb2581463e30c86fd154d32fe3c7918f197e1f3c2838c6d08ba180c1eb877aa547186458251eb91b222e2859c61b154d399630c861b15652b263098ac8986b078c8f54aff865e10f247cc66b0f3e4a8a477c13b1439221e19880e48d0f0cc485946678d9a399216ac2d509e61f6c738929915fe1a1c61a8aa9162a2c4c5628b11156a08b433392bb110e23bc47c86850db61afc3818b1923cf1e3c3e74c3585aa1f6c57f868725864a9c3ed929909e64b14616861d0cca2d445c491e718694b167388c2d0cca18745a88c2f171208b4821c78b208530b630e8c2ca5871f6c57f8687120318745b6468785aa1f6c94c8e710c364a744808b05155e2ccc5668b2f08de08b4331833711121a1a480c4f30fb64a6473889010fb64b0430c8665154e2b0c58491e7845a0cdc3c791e706ad2406960861912021e1458152c18c322c0294ec6191565479e44388f90f9e1c0c36d4f418f0a4a7257fd26523ce141a480c61b0c322a9c116866515fe1f947a089010db63d4438186cd0ea2157c57652bf80b602ea95ec22d25770cdc1ab4fd388ba3f4a95cc55f0ea13d0649283330c361864553822d1e82163c1ad52b78a7e039295ac79f1e19)) (q (ReplayFast.packedGroup 6 0x50ae2268527092150a601e807ea84f14cc8ff43cb867e0f2aa12c87f1f5d508e6e7893aa7fb1a249fe4869841a0ac443448679ac635744338d60a30b359c6ab8d591abe46146b0542182f63592a0fc2db0629507675783711dcd506e457881aa23f03e488f5419824a05c2a0bc105040d505629d84570969239e34d923110ca239c3685413a3ae1244a08c013281f00647ed51438982450a61ecc3d0e214ee637b93b8a81b14c438b540b80d601b41bc54098f821d6aa03c6330c05501608e81728c6318c49528600911305ac0d3475f91121d743af488991121ea2a01c78521d949560799255010140ee031903b049d4dfe37d937e97bf2f7c3bd54018a3e154a9ffc09109dd4ff6031824ea7d70ee49f553fb8e46106a9fcc26501c94fde6048039028a0d929fac3e906d14fce8598b50a7e3092433593ef86c61f0434753ed8cea12a435b53df87521e6c1a083ed27be4f843ef840f00be0e747ba843ea7d71bec12486711ec21a3c1b3845500c2051401c445f8eea180c303845f11e94fa629e8504946b28c451a52058f0248129f3c625035e210447048ed8a9611a43a188ed0d054f961f693dea7c7140c30053e1874a3efa9efc3a522d5244648886daa7bb018c6d253db8c7a46ba9ecc073258a049401c4edd85ba3b729ebd1c50a6a16ca809c0a1021a404a9eac43503fd42c607d90b0a7a7112402787f4a0f701a483d53d1807e045c0de80f1035e4d4403f53cf8a1a345a9e6c1df0b36344a9e5c52d24654f26290859d2465050e4198fe1028542e6084807121714f1e05182f701c94f16293844d091d4f0e2709124a783045c0e781aea2bf1354289915e84470aa415282230dd54efe32481d521b14ef609289c8853300fc14c511183be44429ddc4470976164423853b98cda1bb29dbc71b0ea54ed638d86eca76703cc04053b180ee01cc70485a31d194ebe405807ea75b22ac23953ab8ce647a29d4cf9102bd4e9e30b89cca74b05440d053a382b238229d0c07700e616ec4c6539f8a5e082c830539d8dce141a9cdc13d1f750ce619c83caa73303c40f6903500fd4e5e4e689c38c2618544e153958776069a9c9c6131399347e68f87a8a7231b249858c68a71f168c68649dd8fb643121bac33f07ea0dd24e6c9cd0c3227728f4c6f923d14e3617d8dcb246d4d1e1f8834107520d9298cc17b27194a9e3ef92a69d931bd4764530d8fb64c32957c3ed2631496e37d923ea03b186c9574ce187d63382328c0ed0ca13ede075901c8fc30fa49a34795823a3eda1d8c7950fc20ec28ddc06d24b5437e0bf90de8c4701ac3114e17813a385a805c06b2015227e0e7889ea20b074c8dd4ffd85c64412149c2931ff9418634f906113094e360e88d12a7171344021807ea27b2184405807d000e095a686c181227a13147c88917002e00146864cfd813233f29c4c0551f794d9e3ee9366a70f19d4256538580a6025290ec3f124394e0e3cb87350fa14e063ee865aa6ff4bf4446537d8d1a19c472a537b8212024c2b5537980c211fa9bbc34706c94dd6180865726e704348205371821a195a9b7c1fd26d127964f287a8a6db0ce48f7c1371f8d2e3e39291ee959b2b3430e8b8ea6d70bd484c5369882203929b3c6330cb94a9e1f392a6a5370d341a5879f248a19ac9808e55253629820becde91a6a05f47155365814202943035333886234fc9998d50a6c705b42dc93390b6d4d860b6839ea6bf0e7413883a2a6bb2984992535b82ce0e7a391c31f0e461d529acc7710ee604ba5e8c79f04ce47c2480c90117a218645eb49cb8c1a18644e553578d2a1a3c337847ea6ab1ddc3b7839ca6a7097c11253519082201a9a7c6ab0ef518ee31d80e4a59f4b3c309861917d94d363cf86b6a5c3023414552cd80c2053a944c34d1f9d49c63d092e0a40b0d0470f4bc987121dea5b0cb610b8617645e44b438c5e054a480c60d12012d065a1861916813b2638c86ec9d8f1e7490243e38142028c1f14e958df61a3a6cccec71b323a5274dd28905493a5e7668ed9056636b26d2c0a524e136763dd87529b2336447648da5056a3a6a6c8cd9105620adc6ce4d919b220acc74b4e6994c215fc7344a6794ce4b329a5c2ef05ea1bb29a4c2ef054942b602490aca68f0d0c1b25345824a4342938c451007133e667c8dd124e2338a9a1c15f001e23ea689c11502bd33e66898cf9030e3822689c17b02fa344a9a0c6d7052d4cfe22e8504a67b05c41cf505985ca416299dd21911ea16ca82cc3c720b14ce62a084aea66f168c67e5335868239a283fd07f07314cce25e8d44a66345c48b98754a65f160c0974bfb8eb62fec3a9532d8f3e29843bd532b873e4ca6094877aa64f29841cd4d318986137469853258f424812639c6f10e3e0a925a4cb4b0baa2d22604c345068e00e2530c34b14c12fee29c856894c30d3401c4a538a6e15a24f8c9f114ba178c5fd49f18bba1754530430d85d60c322f0c06d13e1174e60485d30bc231ca528ca5114a54c8e3d08583069a1dea990c16b23fa16ec2c084ae911f1e84447531f9cb61e848e0c77907353d667748ed9083e3a02410c06f1041324e030847f029e0d0486b4c858242048c3bd4c6381b2081a606c34d07352f8e33686f923812f7e09385b894b3083c7ac440988120392529ca5917bd294652885c314a2177452945cf8b9e) (q (ReplayFast.packedGroup 6 0x3940828cc30d5a357c16e8cb51f1216b42d28d57211a34248c38fe91ace06b46b254ed817a07746ab85ad283205e40ca9069198553ae22786ad11ea3e7436a86e70f9a4612a74c1771daa049c8c3508d9aae342484654e79c923592a6fc41f1acd444e34c84c30e7e03ec29091130922408ca6f51138e7e03ec26185212226537e46494dea2270064004873f05c203eca738313055e1a642618521101240dc04082571986357c1398d5d056235843f586d5222622f446294dea9cf1a64170873f0a4221dca72c8bd0e2953866b182e101f613147948d5f29c2538e1388d64a9c3358c262873f0a4203ec6ae80410102203c46794dfa16218542aa54dd9ae2131c6ba54db9aca53660cc94d7998648f62648d709c9339246ad816f032e04940ba8d5903b607646b98d67085618dc1014e49839e07540e98d591ae6359c9a2922702f206642cb85ad198635c46b584c91032408c404923c9033489c2d688191ac24d144358e491abe0bf41388275077635746b1841b041a0ac41e182949c93489c2d688191ac235ac9a28199198635c4264859702f239248dbc7cd1aed39267248dc1001246daa6ac9851ad524261768525095a12bc2cb85ad0d2e35cc6b881e10e2a36844688908a9a706646b24c1792c21cec39e8d6f1ac60bcc48d48938d3e111c2978496867308341588231052a224c19c4a7786621d6c084828c93e327c469f84c51e2d27c625c84bf1a95174e2e989f1182e17942ef8a769b930d8c7df805f029530fe3088c3e9b07360c6e450e98b4a16ac7e5503381f643a2703c1531ecd36c6678828c9a1f3a0468781851c0d2cee0c2818b031a36c2550c0f1206528be2d8877a945728ac5178aa902762a82517c13702722cea515ca2f143604f45154df7a9a637dc2898d6ea9a714642868d6ca1ef03d487b9400a9a306040b154cf888e48a2a66c5210c9e13042aa54cb8c724542a64c063090937960748de4a98f01640a854c58a1a500436b88c7117e13eaa61c06102a150062869400a9830bac40e54bf81ea136c2aa907300fd3a1e164855299970b9c6654e7f802e123a55dca25162604ec55d4e0b9c163a1c73f54bd825606d29c2c109270952ee2c884bb14b952e63408bfc97d72fdc30c8beaa96f2ffc3068c10a96b397423e54b380ce26b68d88619135930be30d861d185d52c606d80d3051252c414551a1835246840d0512784ce0a2a4f9c3a92405277e05280a3224d276e4ed85c30baa27ca4edc9db0b92277a442cf43110a0f2247cc4a311f152c6120833487c70f9c1f1516d814a028c8b654af8ee61ddc35854ad8eee1a42a55c66b0f2e1ada777c7731ddd52a61588d62a94f35743408d68a94b06fc0f75445917651121f0c0a301420f828f0c3ef23c1528e13386b70eee0e6a1f0c3e707c1485605180a107d24852853c92f214e421aa33c7970ce6519a9f7c76f0ee64fba731c037006a0d4a56cce6315b2184c56a4e638c2e186c5dd4607836a181a623cc471cc543be366866695af2b5c308860d15a92b5e56b861b17710d6605180a522590cf631e90ee82670cf4099835888df11bc73142c385863f7aa50c1051b091ede3db87bd0eb53f0e7f3816084b3082c12c47618f123f0c95d43578ec20d5aa4fc8b111a9527661e8494a15342a49e241038206526e299856aa933458c84488751bc2525e1809372a92b18745345493a152020aa48c4710c2a179aa47cf6b278951f6276947d239d52362d69414a39b03bc9e2851123994e2e0ee8d129c3303d49c5458f8b1e179a4e5c9cb1c3225a2a45c51122ad52260fd92fea90f2e3c84449e58f122792a42c64122a12a663618a98957f2c6409d8abea9071854617431f863e1c9c3a9476b8ece1dac03980770b7152069b58750950f1774543547f8ac61d6aa3ec10301fa13baa3dc1f90cbd4eee02693baa8f31e7c1d154778df219cc37654759d7238bc1b88eeca8e70ecc57f4f3187b646ac7985471823e272222ec45d0bf2142aa37cc85007151b63ef83ef081e4782a35c40b0879389621087031c4951a6116875ea8cf1ca4358546581e6419a542ca8514ed29b6536861914ed518e12286ff0d1d51860828200a6bb4d7401c536b8a8a4daaa2fc285050e024c1e0545d8f2e1ca4359545b8afe4cfa754c2e705c60b6c754545981e60b6c106804105620c4443c8230a8af03cc3a0941ea0db192c0f84fe380d203cc16d80d09d9341b48334e47822a07447f146678cce17646234d878ce63b226c1cd831c8e361aa2ac11f0246180aa29c3a722d5514605182fb26e5360e0e38d869923071c0de8d82953b324454e85c518fd513e174825aa3831dc48e0544d8d3a504a832c69d05d24192a25c7b5054e1f847a9824e9e5314bc79454498b3a4c62a23c0e9010151160e980f9104d510e39b85450fa5510617d82aca87f14d425951398fbe4da43e94d8f8cae043432d4d879b1e06f46c34e49841e14bc8304e478386391a68fc1c7038639223a4cd1f0e9107d607581c7199a44e40fa4cb1808e0adc6588650a4a3010403f4e2390a221f2693d251031a06047154ced99da06340c08e2299db349c676543d908206ba693c1831a4d50ee01e80aaa873046c0af54378cda1bdc9a590baa86b372c15252798a7a49e2a19c53d221950c66e587b4a0db41b4188542f85be3fb2a16c4e11a8d) (ReplayFast.packedGroup 6 0x359c8db8d72aadf05e40c0956da1a2355aaa3c5971ab635c40d0864f0b5a35cc29181d50c55438616d82b11d92438414a553f8b2e168ca9f50cd83be076c0ea8d571ab2356c8669547198555ae45895191e963cf46b58697247a1252ab4c4df01e620144629069031a356c67d85230c8e54aaab2c5ad1ae541d62919074a4af12dc0738d6f19f604246ad8cc31ae240460c690689f3f14946b745fb87b217ec17c8cb523523cb437c82af20223e7c20d501180ee150466280e7196a0db41c58393072245e43bd8d570dd21a9c3728d6d267231c46bb809d0a5612dc048859705c2330c6849069202220346ad887f19f61cfc189483d80ee20f28acd1591ac9469e6b282711ab920f61ec85fb0a82331465a91a71ada3e242fe92570b563f3c374883ca34f55941ec85fb0a82331465a91a71ae14cb636a82aca34f039c035851f013a034442883d90146060c32781f3083a365c8d39225004200d4339932caacb4ce401a8d96a0c3165c175810920c235ac29a83392aca559e34d8d74867301c442e886120521fec7c8816302be0dc4002811b102235946b380a104fe33146ae80e51ac20bcc19c8d62aacb48c4ab1d4f71ab9558600b801902be20dc12b50618b2e4184175869f0a5e557444984971ad21114aafc05708fd557645b88b91f223f740af93a9802a095a830c4b709ca139c6b58d69088e14bc4499061116e00549d453439192231441a9342aab701c408380e4aab30f0c0da555583a60b7c47d555181360b948135327811255548d0c1971ac9427e16e82e31ac6427c6b0408982d632d40ca80891ade46846b3838d072a4c9c6b5852f2a060c046bb5327a2f20932044c19902d601cc290851f0a4a35ac6b68d77014a115ca0a8f892aa21e7c3568089264d55560d483852aaa357aaabc0c1019a33ec08585210a3e148c2928d631ad635b46b98d77035a5052aaaccc302d605e41b680c10a3a35c465a81a907120dfc1c18d67234235bc29084db1ad641a463888050d2e555a8d0c16b02ce555408491a0aaab05ac039817906da030428e8d71196a534c66181a9070a0e241bf8d5f2aaa35ac63891790d2e44842708d691aea418c40295579fee513aaaac0c1019e147426485270a5e35b46bb80a501ca0bec6b0820f04aa3f94834555388ae0932aa8c51d014a148429185251ad635cc6bb8457095a023c7c1554f9aca0e146af4dd9a1ae3762aa6c075196a419c03e8d5d0076084c021803921ae35a2aa5cd65070a355aaa4c69d1ae9551ea928d6301f601040408805116253846bb85450a7e35cc6b6951d278955160828cfb19865494aa1c0412a6955060208e02aa7f05dc6ab553d8a4a35daa81c52d2a0635caa9dc4371ac954e62ce8d70aa6f54746b9553581ea0202a99c2df1acd54c60cf8d64aa53258408280712a62004c00c844d1ada54cca94853f2a6a1a746af82ff01c954d6082952500e2148424a85970b3a16646ab8d73032a506473b936b1f06356417f8d631ace07646af80fb247154c6a9895339aee444ca975531820a549429095290922123c34e85970b3a16646af8d571ae60bfc0ca85451ced54a64b0810500e222e47ee952920462324a9285210a8a35cc323952b2a5f358ca96c2811ac954ae07d87410aa954a607282d905f60bfc6b08d5f041e1a7412b5527a22635d2a92c4c11ae1463e17d853f0dce3af428387db006e0ab48c782a6aa470ac41895521870a35928f5c6991ad2529c25e922923d61b42a8fc6990dae3714a8ec5991ae1546e6388d6aaa330e046b2551780da209c7ed88c3003213f2a8ac3d501b20b1417c82bf1bda0cd436a872f0e721c3c6bb4e8f81363a3aa89cd61244a3562a88c25b201a3fdc0018976a9f3542ca7c550f8d3e14bc81190370922543600c8984aa1703ec17584c51e515426a138d68aa0f01c4084950592c23e0aa81c5270a4235b46b780a5217154062fe8c58a5f71cf434d896105ba01b410480110032001c1078d6105f20a9c15682af07b20c4c6ac887b2046202491480811ad6330c97d8d730a62076c62652fb80ee0be42a090b9198a35bc082852525f6073c6ad54ff8e7a1a6c16e870ea9fb1cf434d82dd189a026c04c80111ac235647d2825707b20be415788650552227436a8710989b0b740368fdb104a49a47ea8209041e23746ae82af1ac21c4416292230f6a1b541ea8c4ca9831a6c71b94c0a9f714ec03b873d0d360b746628d611a42219444e87110daa4a5aa7cccc329ef09fc6b254f18e7a1a6c06682dd1ade444c6b580770a76115c7b394f51ace53c46628d611a42219444e87110daa141aa7ac1e103b235cc2fe8d58a9e7237446654f19ade444c6b5845700ee0c1439e896105ba094465a94f11ab2073c0eb81db1ab6355c6b985ad0bf25054a79817102ea0084996867308bd53ce0828197051553c634d80cd0bfa35cc0ef8d57024a365c6b08d2110ca53be44e87149a2334446b254e99ab604440e98f831acd38de00180111c6d06b634b854100ee1ab46af8d7505ba258439a91c501ca35bc0828cc309ba53ac6b694e9035953ae04e851f103953a66ba8d6f020a330c26e86ad1abe1a5c65a87cd1ace53a46ab94eb06e235a4a278fe5237d53a624e84a312c21a8c34b807729d20db4a278ff7100a41a40408179007605c4094932c835b150403b89610e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x11046ad8d6301ee357c35a94f72826298c14281d10332355a19ccd75107a115c6b6844f1ad2111419c8d6f1bee147c6b784cf2b3e11046ad8d710c9e2fb42a888c91156345c6ae827d1ac61d045f987e50cbd0ce641e80250212025419c94d31aad0ce641e844f1ad235c426980710a8200c408480e505b2009404a845b0882356c0aa81a304fe0a041dd83bf294e1a446b18bcb183a2ff420f8d670b86541c6bb84411ab6074413c827f1abe357419c8d28907b15042208d5b00e24ce425685970b5a35c46ab883d1abe1ab46bb8d7512c233f48308d6f02124fe2830c52520c133f616c82e119f941860e8806b2b3e193c39d84d92686155241ed5bf20c235bc2a084411ab6258441e82d905ba33f6aad8d62907b4ce434b8541095a165c2d68d5703a237d46b3959f1d1e33f46b0883d1ab156fe8308d6f0882356c2a084ad0b5a355c0e8859726721a5c2928d771bea56f63e68d669beb0dc46fa944ea0c311046ad8541095a16b46ab81d10b2e4ce434b8071021241846bb95071ace25841b880e502c60bec41c8d612b773f743ac50618882356c6ab81d120c156e622095b51ab556de26d8d70ab6b060c6b8559f81ea03e4acf55b38882356aad8c07f00121242ad7c4b9228156b63a5856eab573f9c83455a985d65302ad3cdcb0559569633986e70d65452e156850b0786452aad1cd091985566626e9598ab4303dc079959f9ab6110466154fb85c253eaacec4df1ae1566ea8c8d66ab33148c83d559791a222daacac5a30929564e8328cc2ab2356346b14ec99986359c20f82df01e2538c6ae80411d920abc1588d6104363d2c79e82a71ad61a5c3738e031ad9563e8338d5cab1b09d46b254fb8e7a0c52898c59b1ae143ae03b896101ca331416c82fd05e635846af8d63041e43ac12b8865113a44c436b94fb1ad9562e175851d0e29524e34c84cb29261252ac4c0f520f5561e2a184b49a1b0b9c6bb82db1ac633dc68655858996033c05f82d900ea258422695850d2e3cf41368cf11ac200cc6ae82db0082358c04088051162123c2cb81771aae168c6868f831ae5561605f8e030082469aac1c2df05da358c6bb810f0a724252ac0c54d0c3a07baabec10b0e9d54c628f844909f554a62a18736a3d735a422391eaa95309dca938d6288831104832c2791ac911062208d7090f31d04a004441ab02357c6ba8961020a01c4ac18d6909a621e46b78539295235ac22384411ac2331417d8d67238a1d3c6b98d570a5a0dc483244419abe35d4a548d6b0d3a560443c8d6f2b0635a42698961020a01c49b983011ace54c4a948d211aae219445d8ed10b2e16640ba94191ae60db46ac9165083a1102a94c3712142219445d859d1da152a643c8d6f09ca52a243cd5832b0235d44b0810500e254a46b585432afa358407295811abe35d417a8d6301f61d04a7b820f05c635a46ae94a7009e0ac4a918879046552a66af95812afa35841078d752b060414a988d85012a3574a538025007645cc34b8d2110ba1fec6b28233050252a2ac0d5812b0754c46b880571aea041404a882309c635bca948d6aab0335d46af8d771ad256046b884d329ee239aac0cd750e7a54ba473cd5d294e239a894d12902c555fe25b84d7095e113c6b453cf88924f3aabec543020a01c40518f14a1d7258434e869b1ad643ac6bb557b85ee358404d82f11ac60bfc6bb806b05b203ec292873f1c2155e61e381b0921335dc39f852501f61a5c16c80e30b2e128c4848d5700d60774a7c8d5f05ee35846e388dd0e2953e60ee806b06e249348139031206e005412e524d801e00449264fa38e7e03ec16c82fd05f2357c6b094f91aba34847d19522921312a448452398136083c91c557785b20bc41798d5f1ace083c1b8825d106e40b283ec73f20f955c66bb80e301ae149429785310a5635bc6b58d731ada12a425195710ce6361c682862f0add55c631e8c58861b14ac18654d183a2074c8ffcd571c730e446b34cf78d5a35ac6ba80e701b2035c0698cf719860424082955b1ade356c6b1874105b60ac41898881119e53346b84cf7841a089c3568d6b1aea1a5c07380d90082132c0408e03100a201c6b6903919ee1fec6b182b1245608cc36a91ff294d33de0878d6f19ee14842928d6b0d5a35da67bc10b1ab6043c6b780e700821a5c04d8cb51c7235ac67b859729a20b941738d671aee1a9435595711aae168cabac7cd1ae555c61c881772653049c99454d180d2401447d8d57039e074c6ac8d670722489a71cc10b1ab6043c6b780411aea1374a9a8697100a203c7fb88cf29a2357c3568d771aea1cec71c8d70a9a308341718256a4a33f940404d0d820e330c020810b1ab6043c6b780e701ae07440c095711abe343428f85212ae635b46b5826d282a0db42cb807d1fce5342686c0e7020e330c0878d6f0216356cab88d5f03020744020809b01b2035c65a8d0d1ad655d4136836d00fa401440282e51062359c0b1838b0726165c6384d0d8216356c0838cc30302074404d8069021e35bc07384c51a1a168c9288d73100a202447d955105ce46dc6b3557581ce041c661810f1ade042c6ad95711abe00dc0c081d101b232d425784b5096e165c8748d7124a235cc327880511be18aaab9ccb50a3e14842918d6d1ad635cc8749414aae3026c0c081d105c6401493d85230a4a) (ReplayFast.packedGroup 6 0x32d40948127006609b41948d770a5e1a5c0928d590132031418d8a65a47a1fca18dc02d004e03940e78d5b19f64264a7040c5806632d416c80c521ea35dc9c7826d0636355c093812906510c6e01682d9004e0c6c87a8d77006603149c7826d0e5603946ba87190d2e4d3c6b580cf0196044ca99954114ca330c265958b02b2060424a8d651ab622ec138880f2a8a3572ac5d53902bd2996220827904ee0424048808d1ab6358c6b794210e82130c5325541aa720592a99c02d05b2009c18d90f51aee00cc062938f04da1cac0728d750d2e4d3c6b580cf017e20ec7c888bb101653a42619539092953a66b78cfb0212356c6618181099641a29c7c0c52b1a358c16f959aa71b35ac136826f0d2e410c6ae8cc32a8235d29a7c31b018a32d49a78d6d264a43d46bb5325806a00cc66d86ad0dc60d3499250f5a1ea03129a7c0c5269e566c1a6831b018a00d465a82ed05ca35dc6b086ad0dca4c969929586a17b009c016810921794d3e279831b018a0b6401a8021005a00cc66d8d771ea635d417682e11ace358c60b891b04de09dc6b78d5d1986137402090f7090a35a218dc0c5063635dc87ac2e12b211a969a781648637031416c811300660c6c29c85430a8a14fc6b78d6b1ae635b4352826d06da549487a8d570b4644449a7cf93278943d601980c505b21a941368cb5024a04a41cb83911ace4e34a7446a58e660c6e06282d9004e00b401980e506360ab46b082db1ac60f3c67b91a6879f0cc439b431b805a0b6401380e5018a00d40108033196a0d3c18d832904da1cdc19884152a66358a194c6a5269d0c6e01a802d004e00841a783c3018a0b6408980330252161c0968d570a1635646b6831b0d2e1ab46b58329214e55d2194d2350fd60f9218dc26d082a48dc64140c5817e0b6408980350042009c01680331abe0bac17482dd05c635dc6b38d631ac2031480f955b1ab6330c19483c3069e0f641e78d5921ea0a9c6f6831b1aba1f3439b80411ae61f2c9c781290b0e355c28581811ada419c9a89086a71f1a5c05f8cb50ef6461c6b58d751c0631b46b650f59abe0ba46b382eb1aee55d46af82e31ac20bac6bb86e71ada1b541748d6706520f646ac83c305ba358c01682d9018a556c6618027203e356c84f8d6f019e032c08980350c9617dc84388431092202446188e509fa1894004844d0b2e35ac5b28d71096e3072194cd5f05ba358c01682d9018a556c66182e91ace009c80f8d5b01ca427c6b782e31ac20bac6bb80cf017e00d40198cb5055a1ed4372832908360d3499287cd21ea1ca46b981292b0e355c9c78d6a818b357c1758d770a7e35b42a18d6b089a15146b98027213e35bc1718d6105ba358c1748d67019e032c06480c505b2044c019872f054e0ab415f83c307b235746ac820b0bee421c42188490fe2239402086291986192cad9509f85d635dc29c909ea1eb1f2c372877a9b6f14fc3718db69a2305e403485230c42567c6b88d09031a34446b28d5b1ab20e0c215903d013205d401a81130b2e43d406b810b0836358c1e18da111c2234442080d11fc6421c1708d611ada346c6bb55838196078472483831acd34460bc8d10aaab075483a489d8d360bac12b8865113a562a76ac6770e0600dc0198cb52aaa355c0bb8ed509561e742518fcb14cd555634b955504c2357aaaad5552b3e0824017802905d6560c04d809d1ac235b417782150a763574aad80e51986042c6ad825703023fdc4029066ab070bac292959f04123f6aaaac02f0052077c0e881dd1ae6356c6b38541203d54de292852f0a5635bc6b58d6d014a246aa96cd5b03a20db407380d31ac601e40c081111aca0e046b39583083e100c44b880904e2563aa83c113036a2042a74c2e51ac1537e0ee806b2b3e201400788fb05d20b7cac88d5e921b1a5c356890d1ad5534e02094a784de3572a46c52505da409a5e4c8bb1ad212dc327959f196a4fe46b5806f0a42533422393c924661ce439f84911aae165c2cc8d770d2e35cc6368ebd0f9a35846b3809b03a6107caaa884b03e605e40b881751aca0d340948bc8a7f312dc32790331ae6148c948d52b1ae940ce22b853b00ee12dc32785471aea13c4a9585251aee4a5c6368f6725221b5437386e122aa17e46ae8d612066561c396809101c940ce02a874100ee32d42d58e6927123e2c3bd8cdb068e093c6af82af041e40ca9a0d59f0a8e35b46fb851f0aa14a460f1854700ee0c144b0929129d24d02948cd7512c2089c25b807709c635a4a5392911ace02447c152918e82193cacf8547083e3ebc43d887d110223dc42888cf0da24a442ab86971aae52346fb534183c6151c1828cc3022206347c194df010934a62a182f512c2556a22dcd5f041635ac4c28865117634a4a9b817908b635bc6b8959f1abe35ac105898510ca233c2208d5b299a1cec6ba4d298a5e1a7ca6e849499fb0bd48204c1d81e22fb60c6807e97971c0c24486b4969b21947fb88bb100a12440048082907b0b9c9a0456f81360ac47ea445b9ae2042429b83391ad611046ad80711aea258426380e52a5a358c07b845b2a0e0bfc17d8d671abe35840e9841f0d3a3484430903710a221ec0f9941f0c8a1ce42b7445b9aea35ac6bb86991ac601c4084896101ca0b6422d93c704e609946b082cf1aba0ac45a6445b9aea35ac6bb86990a5e)) (q (ReplayFast.packedGroup 6 0x385c38a81cf120e356c81b957d04ae4bec6b144fd864235dc295802d004e079407280e70636357c03681251ab2026409380c50b2e3ea46b981db0bee0344468862c89035374a094321805a009c0f280e501ce0f446b3831b1abe01b40928d59013204a409380c5022600d40198cb50f961f343bd8d7303b612046b685291b6a17dc0688825104e21dc42288d11fba230c843862d0786165c27e82ad1ac23a3c850869706da1cdc20d8739083a0c8418a8d6289fb1b5433984fd2b0e11346b544818dc6281a0f4c3831ac9079618d8d5f03ca12046b0820f0a3a04946ac8099018a07a46b585410a8635cc6bb81db2ace3f6a0f4c1e91ade0c6c6af81e50902358428e806d024a356404c80c50226152c6bb85450a7e35cc6b681db0bee11340688827108a230c0d7861d09f1152e107851d024a356406289850d3e219474788bb03b6152c6b9844d0a7a35b20f4c1e50902358428e80d907a2359c18d8d5f024a3564062802d0a6a436c29b8d6b1aee35cc34f81db1d1d07961e88d670636357c0928d590252567c9c68d6f1aee14d429b85331ad635cc3048d6d0d3e17dc0f28cc301e603c46b18d5b1ae216642648bcb191630440b48559197907966ac959f1ade14cc6b685371ae617dc29a8d770d6a11046ad80f71ac6357cacf8d6f0a6a35ac34f8b2303d2079413e8c97152635742ac845a890314741e88d67018a12046b283831c91120628e831b1abe01b40928d59013203140688825204e209c4228fdd2046230c2fa8d77090214ec2998d6b1ade1a7ca86854b8a3a54942484481824a356404c80c50a3a0c6c6af806d01a2211441388c30bea35dc813902307a2359c08980331ada120415683c3210e35cc2a08d6b0d3e1134a6e8490890335b46bb851d0132031403688271186409c4049023104a237436a8f53090217dc6b985410a6e35ac6b7869f089a1c44248854b09f5120628e8035004213f422684491ad635a42a08535090235cc6b784b709c6330c68890688beb147408980330a86151429f8d6b1ae635b42fb9087089a43d21e8c31b1abe01b40928d590132049c062811300660fcc0ec83d1271a21f442285f50a3a150c2a2853f104e35ac6b98d6d118617dc843844d078e503427e45f590fa21141e8938d024a35640ec83f30636357c04c8129024e03140198cb50bea1a5c8c38d6b0f92358491a86e50daa1b9c6b98d6d0a5a17dca8b47c983b203140898035041e0f1c7478d210362149c42e85ef1ada40a428586d505351b9691a86e52a3d17d643e884507a24e340928d5903b20fcc18d8d5f0252049c0898035006636dca9985f51ada547491a8f871ac217bcabc45f5806a0f44a99938d024a35640ec831b1abe049c0948db710fa21141f9811300661f2491a8d61078e17d40d847c980da32d436a87c90ef61b9452c553387a24e340928d59013203140ec831b1abe01b401a8127025236dc41388c310fa21141f98113006632d46b995331ada17dc84383c71ac248d437286d50ef613f42268d6b0b62561aa99cd59140e547603686d50dce296652c8d609b6f32d4a8e8d730a5a14a46b58d6d145f561c6db8a2eaa3b32d4a078d6b2a3a149c6b6551daa661c6c47a540f8b5a561a43ec3d1271a04946ac81d90636357c03680990252049c0628035004e00b465a880b01a21474072951d1ae621f4290851f1ad635b42d69187282921f601a812702520f4440581251ab2076404c80c50636357c036938d01a200b4013851d01ca54746b9887d10c20fcc0198cb51ade33ec85d8d5b1ac6107c18a8739281e35ac2938d6d2a661a5c6908d610dce48d2a99c7370dc6547e3e4877aa81f32d4a07551d996a148c2968d6b281f461c92b9172a71b009c01680e72b3e039429c8d6e87a304946ac831b1abe009c0168d7707a2039cacf80e51ade14d429b85331ad635cc6b685f72a3a4e32a06c6d5246a35829c6cdc32b2e24c21e8cd77024a35640ec831b1abe01b404c80c5271a4e3c068902711a2408c1e88597281a35ac34f940f092d50362cb81251ab216b46b989310bde17dc436cf671ad90f460928d59013203140ec831b1abe01b49c7882511ba0f446b99567018a503436a886c87a34e3c01a91691ad6359418d8d5f0d3e01b40928d59013203140ec90271012408c1e8817502f20664a6c95b119850f4618d8d5f0d3e04946ac8099018a07641e8538f824e0494298852f0a5635cc6b58d6d1f5250529c6c797271921b60928d5903b20fcc18d8d5f00da049c062803310d94e3634b8d77024a35640ec83f30636357c0368129024e03140198cb50ef619cc436d2351ac2083c1e3886d05361b5c6b68e8f269f00d428e850690db0264062811310da40a4422881f036214bc29585ef1ad631646b65235855a48d4153431baa420c6a3f9c52f2952330c26287f3265b1a646ba431b8252049c0198cb504da0c6c6b58a658d4e1abc3bd431b996a04a4093803304da0ca46bb8697024a3564062848906364194661932d14ca076c6b9853d0a6e35b46b7938d29c14cb629781130066567c6b785330a6e35b46b98d75089a17dc26584912a3e22cc6b08841117e421c87ac4fd07864cb2532ccb5065241946618d770a5e1a5c04c8a64863732d40948127006609b41948d77004e00b4072831b198652a40848d6e863700b401380e501ce) (q (ReplayFast.packedGroup 6 0xc323acc1691aae044c3ac47c982d2355c08981dd0eb3057438bd5b92b4513de71b900c835b05a46ab806b018a044c01a84f705ea0bc417982ef1aee357c6b38d6103ba026c0d690272b3e35bc38b8d750d361d647ee84e51072330c684919e8e2f12b425785970d2e2ed4311c8370eb113de0b48d57018a044c013802d01ca246caad80e7021635bc6618d5b030207440ae900b1f22000c40595b700fd0c360b48d57022600d465a81df03a2075c6b98d5b1ab211048d5812b1986299425a84af0b2e12dc6848fc320d104c60988d63061a1016ac68d5e879f147c6bb8d6d0d5a4c941e7430d82d2355c0ee809b00d603141b884050a3a15042a180d11ae635dc44c905a826305a46ab81dd00d6031408980350262357c1b8830d0a3a15042a18dc71ae6188c6bb413182623564096812b02d2355c0ee806b006632d453284f701c614742a0854304da371c6b98d7706da188e431905a89ef32d40988d59025604b453284f71ada026c01a8033096a211c2cb852b0c4635dc1b68cda89ef04c46ac812d0256026c01a8033196a14ec27b8d5f14ca12d442385970c460db466d8d651aee09c42988d751aba35cc39e95010daa464a311c1691aae0774062811312662ed227bc53b080b05a46ab81dd018a044c01a8371061b06b444b8404835b20d481b816521fe1d62098c1691aae07741f9828f022606ac09881b10bde1f2438b81ad1ada316436a9184835b044c0b48d5703ba04c40d880c5013617bc3e487171abe0dc43118d73041e00d40d684b50b2e40c481684f7209106b634b830d0eb235dc43081ad11320ffc6ad47c98a8214ec6b985f71ad91c5e04d80c502d2355c0ee806b03561c5c0688f911b8e237401a80330f9235dc42386971ece35d46b6873d0dae1c42423c1691aae077403580c5204e202401a84af096e359413c82711986462c6ae47c985fe1ab4240471782d200d4019851d0e2e336c356834d265e12d238bcd770a5621b2098c1691aae0774147809b00d6031401a8843108a202441a80d107a2357c09882ff1aee14946b787171eba3d6c6b48cc3237e35d238bc2ff1aee14946b7851d02d200d4ab8824d095a330c25b86e59a1241a2098c51d02d2355c0898035004e00b401980e509021ab46bb85251ade33ec92b90bd1ab612b40988cc2890309b425a836d0b2e40b21e8c843206e083c0f2c37104a905a60628113006a32d409281270252356404c81e507a205a46bb82f506020bec17f8d631ace35846af95a1078e01b437284811ad6503c6b98a2f1ada421c2948ff4890307940b48d7705fe357c17d8d61041e0314240954904ad12060f281691aee0bfc6af806d024a35641808d6705f635841e3820f05ea358cad083d101c602640628113006a217481b90291082409c14d81b10a4e1b5424046e583ca05a46bb82ff1abe0bec6b0820f05ea358cad083011ace038c0928d590252049c0628cb50d2e461c6b587c9108e095a0b4c1e502d2358c17782f11ac2357c372885d0e2e1a5c69047178dca21740f281691ac60bc46af82ef1ac2083ca6a81e502d2358c09282f3024e1c0c0718035096a3ea48ec46e5824a35640f281691ac60bcc6b382ef1ac20f1c1788d5f041e0f4407180c5022600d48148841053606c436a86d7090317bc2858d6c82d321dc6b584811abe1b946618069024a35640f295a107a2038c06b8099018a00d4132938f096a12bc412902702d212dc43f88091ae241a438b818d083a07fc6ad48778902357c3728cc300d204946ac81e505fa359cad083d101ae0264062852f104a21fc38b841d083e356c88b8d648e2f5684a7d8d748dcb04946ac81e50902357c17e8d6705ee35841e38d670882356c20f95a110d209cc6ae4481ab420f440928d59013212046b985310dca330cab395a10e2d1f2ead0869f0e2f49a4ab146e587a217d4368d59d1ae917d6ad48d74890356840628035004200cc24085250a5e14ac9c78d6f1ad635b434b85ad22424f0caa984b71ad2330c6ba873d237e239c402880d1fee21fc46c825b06261b441b682af0cfe05d46b283b9049d120603695a107a207940928d5901320314412887f1fba12046b385f5198611046ad8faf0e7a35d22fac3d100da04946ac8099018a409c0f280e3006a17d46b5923d2a1d17d62d684b5095a1a5c27ec4b71039120607180d705f235841078985063635aa1e8c1e501c6035c0928d59018a009c01680bd019a076c0e781d91ae6356c6b38f8308820bf46bb8cc31abe0c6c6b58321a47a3ca218dd0eb1ae90796013802d0636357c0f280e5064235dc2408d6d0bea356c086957d1ac60f44a788d7487a300b401381e501ca17d46ad8cfb064235dcabe8d630e7e149407383d11ace0c6c6af81251ab2026427e8c4c8beb12046b683211aee0c6c2fa938f269e1826339945c8beb04946ac81cf09fa12046b683211aee00b401381e501ca039c18d8d5f00da02640628113006a00cc0688825108a237474787171ac21b548a544fd864235dc18d95671abd12061908d77005a009c0f280e501ce0c6c6af81251ab2031429584fd1ad61a7c2fa8d5b039e12022fac0e7088233ec2a5d5251e52330a27ec3211aee14ac016802703ca039407383d11ace0c6c6af806d024a35640948127018a00d465a84fd096a12b434b8797096e1dec3398d75182e) (ReplayFast.packedGroup 6 0x14b42908d771ae635bc17f9373217609b407281092a5a330a0b0c1ab02d204c40b086a91ade06ac0d682fd09fa05a46ab81d7026235ac0898027005a14e49b98d7501ca356ca748109100a330c41881812b151aa60d581ad05fa13f434b81691aae075c04c81311ad601ac06285210fe6209c6bb88bb1aea130c326d5952ae913f60988169271a05820d6c1ad1ae911760988d6b02d2355c04c81d702260314126d539206106b60d581311ad605a46ab8027005a058417f938d035a147429080e51ade33eca74810f0212356c4028d63198620c483b818106da3b220d6c169026206ac0b082ff271a1a5c0b48d5703ae02640988d6b018a359413c9071198505869ac94af0d621dd4097413182d2355c03580c5196a06b434b813102c2357c3568d771aea09346ac809903ae117441288dd2b1a358c39e871488bb06b40b08d5f04ca009c01680e72b3e039429a8d6e849b04ac0968a6482c3093466181ad0d2e05841b681691aae0dc427e8d671aca02f40e881d702ae356c6ac842b244a35846908ff7100a117227ec035005a009c01081691aae05841b88d67018a06b434b8131049a330c2e4836d1aca13f46b1842908360d3c48d8d6f2b3e01ac7478d61244a356409780990b063f6c40e8825041612dc46e8d5d2a2a12b227ec1691aae05846b283711ace09346618131035a1a5c0628113006a5684326854309fa10ac6ad8181227a3e440af8597095a12dc71b881c89fb06b432686a30d52150c06295a102621a5c1268cc31d1e35840b48d5702c20dc46b385c906da00d40108027005a00cc65a841b244a483c6ac84ad013213f2326d5a1026205a46ab816106e2359c6bb94fd1ae9172617982f91ac63584ad08e8e849b05840b48d570c9a0ce40d6813102d2355c2208d5b03a2093485e8d6f2b3e1a5c65a8d65050209fc6b18d5d1aea49a4a7e80991aee356435486a31f69093634b82f304ca0be46b18d5f1ac2568491c41318262330c0b081691aae1724126864d9ace0dc419cd0651abd09360988cc30a3a06b401a8027005a0ce40728cc5060255c46bb824d1f3d0ce60488109067235bc2918d728b9304c466184411ab605a4ada8d56826305a46848131018211763689068826314740b081691aae04c46b7851f0a4a148c6b68d771ae611746af81a186e256f2098c0350a3a044c06681691aae2014418815f0b2e12b403c81611ae235d42cd8d73079e358c09885612aae06843d78a6d0b7e17245404131901a21fc4028ff7018214740d68161004e00b4072864d1abe1ab417e93c71aee359c6b094fb07ea04c2326c1ad0d2e05840b48d57004e0dc46908d67198a35821e7c1691aae009c0168716835b05a46ab8113006a06b425a84af0b2e19346b784e5198634241e780cd0182057c7f3886c879f00d40d684af0c9a35bc2728cc309c235a402181691a1212dc25a85971aae044c1e78d7303be057c7c8880b01050f3e3268d6f035a05840b48d57004e00b41e78d630e2f451c0878d67212a0dc46af43cf806a06b4257864d1ade13946618d7502d2355c013802d2b420f3c0e881dd1ab6359c67d8f8321d635da326c035035a12bc0b48d57004e00b438b8cc31a1220dc06681d103ba356c6b3901f0c9a358a46cc04321ee3e746b6464d998635c4acf84b71aea41a43a0880f119e19342aa4837806a06b425a81690e2e330c684959f095e12dc2cb8d5702261d66ad5815e8e2f00d40d684b51ae212bc25b859702d2355c0628113005a110427195b91ab635d46b481d10c9e41840af8d77107634a44678d6327f24d021e7c035035a12bc25b84b50b2e05a46ab80c502260f3c0af88b51f22000c9d743cf82d23422186c0c51e7a358404d907a835b05a46ab80c5022614742a0853b0a6a35cc6b68d6f03be0274acf81ad116a097638b8d56835b05a46ab8541226235ca0b0c1691aae031408981610a3a150429d85351ae635b46b781df013a567c898903082c305a46ab80c5006a008418684ad095e165c34b825d1ade05846618441217a04246ad809503a209940bc91291abd05860d68d632b4200d418684ad02d235c468481611f22202c88a8d74835b09746b78035061a12bc2568027005a06b4087891b19fa426cab8425d806a0c342578697095a05a46ab80c52b3e1d646b98d7110fa330c41b81611a12136c6b188391f220f3c7ee880b1abe01fc003825c90fb110419c81831ab520de01a830d095a35c40b481611f22342426d880b10ed1d66acf8035061a12bc34b84ad0b06165c0b48d57018a044c65a81df0a4640c404c924d1ab2357c0958a64861b05a425b830d1f22202c41b8cc30eb2357c1e78d631a1221dead0906890db13846848d7520c635a222ec169006632d429285231aee35cc66d9325069a540422e812e879f00b465a81ad05e2425448d9537079e35ba3acc83719860c347c8880b10723f7425b80c50f921d646b180c1035920de186883b119e12dc016844109ca138c6ad8d6f1ad235c432793411792358c0d68d292a791d6625b80c50eb202023e4d3b30eb3001c12a430d82d2355c01a8cb50f92359c3ac80cd03a2075c6ad8d59088204ac0968cc3061a357c0b084b5106e461c67d8847863635da0b0c1691aae044c2cb8d0902c120de0d68d63018a00d465a84b50d2e461c12d8d7710ca1cfca77430d817a)))) (q (q (ReplayFast.packedGroup 6 0x508413c8cc2880707742cb86430c8a07cc0ac8402850305846ac81311ad617bc2fe89351ad906c60b48d57026235aca9c8441198604b41788d632b4205a46ab82fd1ace077417b8d61013603140d8412d835a35cc0b08d59025a04ac0b48d57018a044c0198cb5049a17241408d77065206cc136836d20620774ade4281850213f466181311ad65634a7045c9826235ac0b495391aad13f609894a91ad5117629e830d8bfa1412140c1ad1ae609340988d6b02d2355c013802d1ade471429b8d5b01ca07440848cc3030254e40d68d7302c235640988d6b02d2355c0628113116a208404e84bf1ada35a42fe8f56849b009c01680e72b3e039429b8d6e835b09346af81ad2b4256420d6c1611ab2188418681ad06da00cc1268d5f05fa09b465a812d02560ca422e8d61013635dc34b81691aae077c0988d6b0b4601ac0628113004e22d441387f3117635bcaca892f050235b4a1090131ab5117691287df1cdd06b61268d5f061a0bf40b48d5703be04c46b585a302c23564096812b018a044c0198cb5222220ec45d81ad2062026c04e80131ac235b424b83d90d2e46a413686e907261dea0d6c1311ad64e340d6430d849a357c0988d6b004e00b4186845d01ce567cad08d6f1ac633f417881ad9aee4cb40d6445d9ace11740988d6b022605a46ab830d222220ec45d8835049a357c0ef85a302c23564095806b018a00cc81895510026358424b82f70d2e09b43cd839c88bb0c340988d6b022605a46ab9111107622ec1268d5f03be168c06282750502358c24795a1002640c2186c24d1abe05a46ab81df026235ac2d180c506da56346b18d652b4209e41388281198635740208081101e0c3483d88bb0d2e49aa140c27929ad093627e8d5b049a358c0988d6b08ba35dc34f81691aae03146b285c901e20a022e4c1df0b46068227ec24d1ac604c46b5845d1aee1a7c31181691aae172427e81ad06da0dc48ac8d668c4704c46b581691aae044c17782f31ac2359c1b886232221172622e8d77049a358c0988d6b02d2355c08983c30b920bcc6b3837120b6431c88845c9849a358c08581311ad611746bb869f02d2355c0ef85a302c23564062802709fa567c0d68d6f06e2404c6b38d651ada10a449781ff02f2557227ec1311ad611746bb869f02d2355c0ef85a3018a068222ec24d1ac605a46ab81df026235ac2d180c502260bd49c681b3116a40c422e817906e2356c6b3842d22e906ce0b08d59006a00cc04d809d1ac206cc6b6445d849a358c17a938d02d2355c0ef81311ad6168c0628113116a0604a1082818502330a126c1691aae077c0988d6b0b46093466184411ab632bc6ba43d18dce5102156c69f03410936ad081691aae077c0988d6b0b4605846ac80c5006a00cc0d0869f1aee093404d809d1ac235b417d81b38a7e1b9c15681b30a1509360b48d57018a077c0988d6b0b4606c60898d09116906868eb9411092d05860d8824d1aee05846af81691aae075c04c81311ad603140898027005a0bd49c683d101ca556c085810f1986356c6b781810a424cdc80581a11ae50f461268d7702d2355c0eb8099026235ac03580c50a3a14fc2a28539104e35b46b98d6f11760f420d8c24d1aee05a46ab81d7013204c46b5806b018a358cad0845d104e22ec0d8853f0a8a14e46b68d731ade0f4622685a32a4a123a0d8cd632b4205a46ab81d7018a0264035845d104e239440f902902c2357c1e88d6506e2359c1b681b1049a35dc3e68d7309fa35840b08d5f041e04c46b581691aae168c1268d7703ae031401a8cb50f8a18b42f785f71ada142c36a86e105360f0c20d84270f8513f60988d6b02d2355c1268d771ac60f440b08d5f06e2359c3e68d730b4656840eb80c5013201ac22e882711ca00d431685ef0bee35b4373850a88bb05a46ab81611abe0f441b88d67049a35dc0988d6b0a5a55d21e8cd63036205846af81311ad605a46ab8027005a0f4428e85212a06039467d8cc3121e356a1e8cd632b4211720d8d5a1049a35dc0b08d5f02d2355c0eb81311ad60314089803501c60c0417d8d671ac20dc41e383d108ba06c429385ef1ada1cc4285424d82c2357c0b48d5703ae04c46b580c50d3e14bc12686a91ac6568427e83710b92359a354c24d026235ac0b08d5f0d3e05a46ab82ef1ac254e4abb424d826235ac0b08d5f0d3e05a46ab8113004e00b412686a901ce567cad081ad01ca35bc6b183710a6e14cc6b38d651ae635b42149101214d1aa60988d6b0a5e05846af869f02d2355c0eb809900d6031441288271fba22ec27e86a91ac61f2c4c28cc30032001c24b815920051aa60b48d5702c2357c6b281311ad614bc0eb80c5013201ac4128fdd0d3e09ec9188d5c89fb04c46b5852f02d2355c0eb80c5013205846af869f201909360988d6b0a5e05846af869f02d2355c0eb8099018a0db480681ad826235ac0b48d570226009c01680e72b3e03946b785370a6635cc8918d6c82c304c46b581691aae044c013802d006605840d680e72b3e56846b78d6305e2425467e90bb04da14cc6bb8d7306da35b46ba8699224506b60b081ad02d2355c0eb8099026235ac062824d1aee359413c8d7519861a64838424d813205a46ab81d7018a05840d681311ad6044c01982ff04da0db412641ad826235ac0b48d57004e00b4019851d0a5e) (ReplayFast.packedGroup 6 0x3574073838104da3cf410490e11ac1152e8d384fd8082039c0404403818a165c2ce8d57072205da1e7cff71162261400c922886a70b74ad080c5101240dc83487c902f245bc684430d9aae077484642bb8cda1a4a14dcd971ab103060788d5b23422584ad08d632b3e35bc03c8281123635ac26580e700e633f46bb8699217603c46ad957d018a05c4868829b18c61e842d98f490eea1ac453140bd92c256846b1959f1ade01e4140891b1ad6355ca9c8d091aae2584ad08d632b3e35bc03c8281123635ac26580c1017a02fc15d8d73217601d46af869d2ac2557424842bb9a12355c4b095a11ac6567c6b780790502246c6b584cb01820aec126959500ea1a746af42bb899622dc45d8f91101e341c0028082853756846b180f12a76356a140ccc32b42358c06080c505ea0bc41778d771abe358434d8d2110ca22ec1408d6b099637045a6859702f205c46844281998656846b182f11abe0bd46bb869b05de3584690886111a222641798d6701e2356c14091a1043b03140b890d10b2e16b41b68d7320b624c442f83c30bde0872140cd571a1256846b182f11abe0bcc6b3837105ea35dc34d82ef1ac234847fb880510c23e44acf8d6f017a37d40ae8597000a020c25b84d71a8e35a2126c0e72b3e35bc4b095a11ac633f46bb891b01ca35ac2998211089a35b210fc0691e7a33c46b08d5d01360b940209002843b3f3c6ac4211899648a20d8c075278e358440288bd12c2039484a82ff1ac635dc39e852b199501966ba896109c235a4661806900ee03146af909f00ca35b40d88d7702c2358c14591bf100a3fdc1088d67043a356ca288d6121420db41b8816f1aad0876ad08069018a074c0d9908d1ae616b48d1421192c201dc0b08d632b420c049b98d5b2aea06ce0ea8db4836301946b680771abe427c66184e11ad2010c4b084b70a6a151c29581b101ca246c0738cfb051602042fa8d5b1012074c0ea81d1039e359c6b98d571ab20e0c40c41b19aea357c34d852b0892330c02180d721d6359c0d88d6105de358c14595a1237e17d440281dd1fee355c12d836d1c9106c61078d210dae21747fb9029117e201414d8f9901060f0c1e385ef1a1206ec6ac406580ee357c84f8cc309c235a40218d711aea12dc06284f300ca35dc34d81b101ae06cc6b182ef063a358469088611fee23444028c1d0102020c6ad80bd018205e4684916502e2081c6b985970c8a18aa0d9cd751abe1a6c66183052b4246fc39e8287100a20341138ff7117a21fc69082570626084415d887111d21b7c38741b189c235a40218d7512c212dc29a807701ca246c0738d63252e020436a8805117a53fa032c45700ee427c6ba896109c235a46618535018a32d40b080651ac64c0c8df880520723fdc282929718da1b543738d61041e3484850829b0d2e0db41e195870afe1e6494a8f8b06a506b666180c109c235a402184b70102202c42888051fee033406789611ae201dc0628cb50a6214a46bb8d6d02c2358c03294e31abe0a2c0b2830105f6359c6b0908d21420db40b790d11ab605e40b4c649083e07ca0b2c96100ee14c46bb81611ac614a46b680c109c235a402184b70102202c4288805019a35c49b98d5b252e063432486d50dce07cc6b0841d083e3ff46b3406588ae01dc0b084e10a6a0a1c03286ad0072561c10f821d28b64a520b0c10f19f904b66ad8cc3030204b4ade80c1019a01d4098d27b1abd04b64b0812d05ea42ea096cd5b1986358c096851d01ca04c46af87cd2a5a330c09681811d9235d2098cb732b7904b617f83011abe2dcc6b340c5806a04c46b581611ab2031428e852d0a4e0a046b940c582c235640b48d57018a044c013802d035a35cc2e48165036235dc0d9854501ca04b46b78cfb218604246ad8d63198606044bc412d82ca06b46b9824d0b9204b46af81311ad605a46ab80c5061a356c0e881a1aa920682186c165036235dc0d981ad1ae609342e4812d1abe04c46b581691aae01ac0628027005a11049b595251986358c847830d117222ec7ee880f0f92055c834430d826235aca9281b11aee06b46b985c90a8a05846ac8035278a0a061868d6c836305940d68d73004e05846ac81b11ac6430c6b781311ad604b46af869f049a17240b48d57018a06840e88d5b0882152a0d8c1311ad604b46af869f035a35cc0b2824d0b9205a46ab80c5004e00b40d081d11ab611048e28cc32a1635ba0b2c5c9025a357c0988d6b02d2355c06281b102ca0a046bb869f29f2359c17982f91ac635847d18d211ade219445d8dc3112635b47ab8d6882cb038c2e4812d1abe06b46b981311ad605a46ab8113017a567cad08d6f1ac60f3c17a82ef02ca35dc6b088390d3e56ea140c5c9025a357c0b48d57018a044c18082fb1ace35840ee8371215506c62e4812d1abe06b46b981611ab205a46ab80c5022617f46b6809d03620a046bb83011ace07748454281836205846ac81ad1ae617f46b685ef0b9204b46af81311ad605a46ab80c50d3e53e46e28d670dae0be46b041b181c617240d68d7302d2355c08980bd2b3e56846b78d63079e0bd417781651aee358441988bf050104b60d68d73025a0bdc6b082ff1aee026c06282f11ac656840b48d5700d60bf46b381dd104e230c14088fb109620944319027106a038c08981b11ab6107c20188b5122e)) (q (ReplayFast.packedGroup 6 0x18c01c844f08aa35ac37984cb0d32099460f425180ea09446b790151ada0f3c1628d6a879f09446b780750a6a0ce2162c2511ade01d41628d730a6e0ce64b080e4858b09446b780751aea149c05e95a100da330c4b080e50a7235dc34c82e120ba0a061628d6484a301d405e830500da330c6ba896109ba039414086931ad6444c6bb82510a8a14fc1368d731ada0db4316954b0b461a949e280051176203c134428180da330c6ba80bd2b42031419c8d6b0d5a150429d84ab1aee35cc6b6826704c205dc140854a86731a5c28e806d1986137405e87412b42444c6bb85450a7e1cac6b98d6d210222e481188bb10fe2324407952b1f8a41a43228d5b02f2081c20e9457062e358415787ea85a70b6ca9142c5ab060a060ef8d56817b02f46b14269898a54d205ec0bd1ae909662a384d11bee43dc22495350e0a201445284fa841f55bc6ad40bd880a02f44b0869b0d3a35dc6b580c185ea0b4a05ec06d19860304039807500ee355c05e8d5f1ad6132c1078259132a0dc46b38d6504f635741058041010220144588ff7079e095c6bb80cf0c990966060806d198601dc6b584cb00ea357c03980bd06da08746ae827b1ac9083e0368cc3018201dc6b584cb00ea357c03980bd1dde083c1b6879f073e09ec6ae821d84b20104928420f8182083c03b80750d6a01b46618d6b099601cc6ab80c50f9a35cc29695952a7e077c45b88d1138618aa107c06d198601d46af8073017a359c174830c81830b146bb896100da330c10e82691abe1ad4060909b01ca358414082f31a42359c4308ff711322344402820f00da56746614269843a0b146bb896100da330c062909504d235ac26583ff1ade14cc6b6844d042222ec407826704de35740208339010602f4220c17921a10ffeacf8339294d09a628e82f112c2031448d8541094e35bc6b983ff00763e341348ed487ff01b466182f112c2246c6b784dd0e76567ca9a880f119e15543238d70843b0874202433980da330c26580410a3a031470180811ada201429e88b11ae61254aca954b2a7d08761628d7712c201b466182eb0182426c0728d6105020bcc6908d6710c23fdc44c88d1100a08746b5852f049908760368cc32afe01b4661820fa0d205e410e8d0881830bac4b0806d1986038c28e80c1049a35ac48d85410a7635bc6b98d6d0e761374a75889d03b607841078d591ace35841ec8d8904163572126c4cb0fd903060368cc3018a02f412680c1117205e47ee913321a10b164b0806d1986058417a8d6f01ca567c28e85430a7e15146b58d6d1ae6420404e88b920463f7470180411aba09bc6af8db31a42359c6b0872f1b120b141ec83d51bd90a4eab28d56833300e422784571ad235b4267940081130b84813406daa5e53dc0cc8d7712c201c40368d6f0212022429a80e51aba0ce46ba873d05b256842208d5b0d36082c12b8fa5206e0ac443d8d611f5e0be46b3419992c201c40368d6f0212022429a80e52b420c142208d5b018a0bfc17d83011abe35846b3841f29ee3574142886710d20a4c1b683712196355a063c3ff036902260368d6f021225842208d5b00e235ac04480c71aee14e407282ff05f60c046af8d611ace348481b887b1d7e558a063cd6b00da35bc6ba873d29ee35748f5882309ce419422d4089821235d44b080710d3a1a646af8d7705fe4102036c3391aea1d042208d5b018a01b46ab8491018e35ac0cc8881119e35c426c952b1f8a35cc2d68177011205c20ccc4411ab603147d78d671aca066481e40c785ba1484261869d2a5623248119037226901b616e95a11aea11046ad81d100da35ac29084c3289901b62488d71018e11046ad81d105ba01b46ba87412b42258403884d920ea35cc43e809109c6167c292851f1aee35b47c190331ace5094466459f85ba01b466f40c78882356c0e882dd00da56846ba809d018e00446b684570a7635c426c81832a5623249a190370b2e43f412b456f8a7e0bd4aad44918882356c3278d70878b148425c90f084a30c146bb853f1ada15146b99525089a0274104806f2b3e147406282510426086c6ae8d6105b60ac4354856f104a409c4a8874110de408c915848f09221b64a9f85a10b3e168c4798d57078a38e2354c62d21991a4e6b187412b42150c29d8d771ada1a4c109821b1aba33d46b046938a7635b42a08d730a8635dcad080c504da18b4ac9854b89ba152a316c1df03c247fa2a5c069013a0b8428e907d20f634ac01d844f1f191206ac68d7109b6150403a8069196a358c31684b50b5a43a46ab8d0910ee201440488310d2612046ac80a10a960392349d59f05fa0bdc17f8d671ac235dc0ee809b291918b62278d690086115c6b68d7109b643dc2e4c7411ae90ffe1e183fe872f1724a6881e306da358cad080c52a32359c20f862d072e35941c2838706fa355caa695071b9918b66b38d610142356464183c71286266c311c3af08750e5e2e494d106da568406283c306920ffc44b88631012406caa683971aad17260c0954a8a97152c0628d631aca087c0bc90c11a11087e1388d5d101a21fc4029039018a17246b386231aae0e1447e821f03a6356a311c805207217246b382711aba203443f883101b232d40ee821f06da0e1c1be81630b2e1674a8d421f81ce035c10f826d1e7a55cc6b08cfb1d7e356a2e4c0d704e2) (q (ReplayFast.packedGroup 6 0x357c16e806d198603140bb817106da05e414988051fee428412a825b1ac2001c34b80a3282a441c0728d6d1ad20bec12c8d76852709ac0cb8d6f049a35ac0368cc3017a56840d890691ad212dc22784ac84d709ac6b3816f02d209346b580770526355c0eb81df1ab235cc05082ad9f06211a149c1971ade05a41268d6b0332357c05e806d198616b46b88d7309b6191c1a988c9252109ae0b7824d1ad607740f0829282df065c6b78169049a35ac03b80bd0332357c16e806d1986568406282f71ac209ac6b4804309a206c483d8e37100a027400886971fee237c6b6941504aa14ec1b68cc51ace0dc46b28d5721a205bcaa3426b85ee358405181971ade05a41268d6b00ee02f40cc8d5f05ba01b466195a100d2113c1359027013a35b429d8cc501ca359c17d8d77055a1a5c4848e37096e3e22156c1991abe559c4e9426b85ee358405181971ade09346b58077017a0ab413584af198a03942568d6705f62422135c2ad032e35bc0b4824d1ad602f40cc8d5f2b42150c29d8d771ada1cfc04e830309621a5c1358c4d1acd0c0e2cb80bd0332357c16e95a100da330c0348169049a35ac29d8d6d013a209c47285411ae6065c6b78da11ae10bde0cb8d6f02d209346b580bd0332357c16e806d19865684034809b1d1e371c813869711ba20240d88d69089e0ab490c91731ada35dc36b873f0e250ab60368cc3017a06646af84b706a506c602184d12a69065e0b4824d1ad601dc05e81991abe0b740368cc32b4201a429a81971aea258407282fb1ac2026c0d890271d1e202434b91bf1eba35a20d8c197049a35ac03b853512c203941808d6705f635840b481991abe0ab40f081d903a606c425b8d731ab2356c8508fe529d90b160e88d5a832f065c6ba426b82d202f40cc8d5f05ba01b466195a100d203147ed900d000e0db41b890030882355a0cbc26b032e35b46bb824d1ad614d40b480bd0332357c16e806d19865684034873d0d3643ac70b82ad9ace07740f081d31aae35cc6ad912f111a3dba135cd7702d202f40cc8d5f05ba01b466184b706a635d4483873d0d361c520cbcd7702d209346b580bd0332357c16e806d198656840cb8d6704d6505490c84b71aea0c34a6085ad03c235ca135c199049a35ac03b9015017a0c146bb81970606359c0b48d5f05ba01b466195a1018a1a5c13584b709460c340bb85f50f3e53d4ad28c5884d706641268d6b017a35dc0cb8d6702d2357c16e806d198656847c4859729f2355c2d68d711ae607846ba84df29810946062817921a20dfc6b24197849a35ac29a831b02d309346b58077017a06646af82dd00da330cad0851d02d20c346848d67198a35840cb8d6f04a209ac6bb8f5d1ad2010c03e88051aea3fdc34d8d20832f065c6b980bd0332357c16e95a100da330c0b4830d1ace09346b580770a4a147c6bb8d6d014a3e0a135c24d1ad601dc1288d770a5635b480a851d017a06646af82dd2b4201b46618169061a359c6628d610d2e55c46908f891fee20144364251832e35cc05e81991abe0b74ad0806d198605a41868d67049a35ac03b9504832f02f40cc8d5f05ba56840368cc302d20c346b3824d1ad601dc29185310a5235bc6bb8d6d060240520b4c24d1ad601dc0368cc3017a06646af80c5196a05a4868817106da16a42d68d711ae6148c29885291ade35dc6b68d7512c2115c80a84df05f635848508ff7100a4ecc8df803b1ad2298455b8f5c82d303341268d6b00da330c05e81991abe56840628179264e05dc2d68d711ae6148c2988d6f1aee35d44b084df21b60d4c6b3884f1aca065c0b48d5a849b031413580cd049a09442cb8171264e05da135c1991abe552405e82dd00da330cad0923d0fd9055e1b680c502f2055cab64251849a01cc135852704a235b2135c0bd0332357c16e95a1034109461288d6f00da330c80a923d017a06646af82dd00da330cad08f291aee35d417d869d1ac234844328ff71176201424980092765093605e81991abe0b740368cc32b42355c1358697055a35dc6ba84cb049a14b46b995392b7a0dc4a2788611fee3e444028bb5000a4eca156c06d198602f40cc8d5f05ba5684190426b9aae02f40cc8d5f05ba01b466195a100d209ac6bb869f0a5e0ab44e98fdb201a23ec003815912ed09ae6ab82511ade02f40cc8d5f05ba01b466195a11aea1a7426589d31dba417482a8d6d1ae604b41358d611a423fdc40286e484d75144373802b11e9094605e81991abe0b740368cc32b42131429095490fd906c60ee8d57017a06646af82dd2b420db4a734199817a0c140368cc304a20bfc6bb82c51ade0664a708d6a8333066412882ff1aee02f41628d6f05fa359c17b8d6105b256840368cc31aea13741e782651aba48640d8419984a20bfc6bb80bd058a35bc39f852505ee358404d82fd1ace0b6406d80752b4201b466180c5096e0f3c6ae82132a4e35ac6ba81991ae6120434b84a304d605dc6ab81dd2af506660368cc300d203140f0959911f600ec4628198879f026c0348041056208340408805101a40e443f922b052a0b4c18883f70e0e23ea162c25105ee358417f8d77017a56840368cc31aea1cf4a718d5d23260b4c36a86d710f635b44049427237e35a20d8c213017a01b4661825105ee358417f8d7701c6036c03a80c51ada1b5c0d891bf1ad2) (ReplayFast.packedGroup 6 0x35846ac846704a904c600781651aae02f4073806d1986066420e8131101607944288d5b03a22a8430b81f2826302f4073806d198601f40b78003026107962158d64833301ec6b1800f02ca355c05e806d1986030c09881df03a235cc6ad8cfb02de20147fb81991ad6542c8db4199817a05946ab81d11ab633ec0ef8d7303ae356406c80d501a601b466180c5196a46ac0cc81e51ad2172446c41e580c6113c01c82091f16095c2d58697220d066605e81651aae07446ad8cfb00da56dc661416f817a05946ab81d11ab633ec073806d198656dc834413180f6358c0b28d57017a039c06c806d198601a447d9027200617844029037000e165c8348257096e123434b84b31ad5030e0b28d57017a039c0368cc3013602640618d611ab2119c7f4407b801e05946ab80bd01ce01b4661810b1ab607447f48d6506da10a4009809b0132544a009c1651aae02f40858d5b03a2043c6b780e700da330c03488fb100a05ba007c1651aae02f4073806d1986359c0ee800f1ac6042c6ad818102625644007c0bd01ce01b4661806902ca355c6b381dd0026409c81b883511f6201400780d9018e35a40cc8d5f06e249ec80687c903ca087c34b807b002a09a45da8d6b0b2e441a0ccc00f02ca355c6b381dd00da330c03480bd01ce004c47d8805018e35a40cc803b008235740f4c213017a035c06a80d300da330c062826d0d2e00e46d2844f1ada35ac82e8d748333003c0b28d571ace07740368cc300d202f4073801311f6201406290032ade356c1268cfa818f01b46618043018d004e0078d6702ca355c05e80d5018a026c04e8003002235846b680131aba08549ee8d69018e20147fb81e529c6357a063c0bd01ce01b466180c5036201f467d820e802705946b380bd01ce01b46618013061a357a009c0bd1ace003c0638d5b19f601b4661809b1ac2004c00180e71e7a1a5c6ba874109ba020440288b1117a243438a8d76818f01b466180991ab205946ab81dd017a039c0628181083e419c40281b5112a0f0c200400f9ace06646af81e9018e35a4062809b1ac2086c04e8d6d017a03549ee8d5d001e0db40b28d5703ba039c0368cc31a120572126c06d198602f407395b7010105760ae8fe720cd031e0f4800f00060db40b28d5703ba02f4073806d1986031c6b1810f021635bc6ad84d10302373403f40c783d202646ac800f06da05946ab81dd017a01b466180c5049a33ec6ad818102ba20e443180c6849b0c141b681651aae02f4073806d1986151c2688111049a20c40ae817904a22034407887f119e35d43a0952b062a191420e820284a301b40d88cc2849b01b46618805036107a61b681651aae077405e80e700da330c03488fb204e201441a821f03d206c46b4421f82ca355c05e80e700da330c03480c51ade33ec0878d5b1ac641dc88295591ab107a60b28d5703ba01b466180bd01ce035406980c5196a35941be83870342357402095b720f506861098dd8833305946ab8d6703ba02f4073806d198649ec0cbc16504b905a6325862a82cb0594202819711be02f40b2810b1ab6043c6b781690b2e06646b585ad1ae235cc0ea8da08333065c45880bd02ca043c6b781690b2e01b466184c50a42552424a4197900a02f40b2810b1ab6043c6b780e700da330c0b7cd7109b640420b2c169017a01b46618d63032e35ac2d68d711ae60594ab48d7482cb35c40368cc302ca137c6ba416582d2065c6b585ad1ae635c40368cc31ac605bc6af8353119205946b785230c8e4a420b2c8df02d2065c6b585ad1ae635c46b1816f1abe0b740368cc30b2e02f407380d700d204346ad81d50c9206cc6b6862b0c4e14c40b285ef1aee48643948c58832f358c0b78d5f05ba05a42cb8197100a22c47fb94dd2a92095c00c8492832f01b466180bd01ce03140cb90d102f2536c834419780da330c6b1816f1abe05a42cb80bd01ce035406980c5196a0db43d081971ae6169c6b884c909fa02048348d5d008609447c58dd91ad1065e16e806d198602f4296819703aa356c67d952504d21f24004917710c9065e05e80e7034105be062816f2a4243420b7cd6302d202f406b806d198632d40b5816f1ad616a42d885ad1ae23f2c6b9826d19b61a5c6bb8d750a620b84ab4873d29c905be0bc80bd01ce01b4661816f100a48f4834416f82d205e46b18597017a039c0368cc3018a22c46b288fd29b209c408893c51ae235746b69067043e1a5c24a8ed10a5e35a46bb942719ee1b9c6b04169818a05dcaa781691ad655240b78d6305ba01b466181691ad603140bb8171264e02f407394db0fd905be062817702de07a46b3416f82d235ac062817702e24c9c1b6816f1abe552405e80e700da330c174810b1ab6074c0878d6f098a13da0b7c0c52a4205da0b4c0c502ee05c4993817906da02f407380d900da330c65a81691ade33ec0878d5b0352358c1c2838307120dfc6af8d6718e20b740e986972a2105a66b880c502ee05c4993836d017a039c06c806d198632d426d81691ac6042c6ad81a904ea0e0c1c4837f1abe359c63882e903a61a5c27b416980da151c0628171017a0c148d08110817b02f4ad0824d1ad605a40b781970a820a046b94197849a35ac0b781971aae07746b3816903ae3564050807703be0ab46b9419784d6065c6b78169049a35ac03b80bd0332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4c14d863722c609ac3c184a30b76396c1c887750d6d0ab60fc8658853f103c8b142938fba1ccc39a8787052628145018c8d0c6e363c07242938f120a4c14d829f17162e4a14fc6371c0a240214dc78705010a4e38187870526151c3a1891911460a6c1408c351bc10a6e8b1828085271f7439987350e061e1c6be863713da27bc07282930bca197c0fc8a8285271e1c3ae87ad124624a447f87ff0db61d0c2878c3684e318dc3ee8c4484b31e1412c425d8f0a097412a872104b30964635425d8f0e1e143c487830d921b3c12e8271181e321c5d38c950946099c92142718f061b241389245140109c639987350d9e1b244b087870f06039414982710c6e1f346448c070efe19ac94d82670ef64294a3c812902e10a4e4b0878917422e1c2518f4927fd09c613882819636187461b42718fba3114135cbf90c362bc212ec961192e322c60886370fba458c1808c4484b71e143948c6b0f0a096630c8c4084ab2ae464d425184a204e409d8abc84a32c5c09b8b788427334410985dd0bc63172126c0a500ea0bfc95b421f814a14f4072406d80da369c6c982b11b3d086e3dc87c10879084e6688c8f19a2175c633420f87ce10fa0f2c1e5152e2a042df8a8e83d30d24944417d82fa07a46dd818b19dd07a60c2817f19b9079654285d522c106b6682850a834327c42688d44833319e49384197812e0b6c1598fd482df01d40d041659a4e343a0aec33723dd055e37c86ea826320b40a0412d8df20a7c37840c79d361f84062c11f036d030e3bb876f073502f637f824524fd022629181e111f501ee07b808880db01b476582b51d3901b615b82b31d31019617a874b066900ee07c916680270fb49f0400f9832308460d8c24800b001401d8d5f001e359c16f9590801f00ec6af958d00ca0db401d8d5f02ca355c0368cc30026356c0c08005019e02f40738d6302220b8416d800f1aee35846b58d751e7a561434b86ab1ada46e491d950880cb05946ab806d1986004c6ad8181000a02f407380c500ca358c16d82df001e35846b38d6b1aea132c8348d97100a3fe46ac40658076357c00281651aae02f40328d611a1a529a032c0651ace00ec6af81651aae01b466180131ab6060405e80e7018a365c6ac94d32145019605e810f1ade00ec6af81651aae01b466180131ab6060400280cf0196039ca69807d100a537c939403b9aca00141748d6705d635dc05e80d5213e35bc0b28d5700da330c0098d5b0302033c06580e70076357402090671016203c42888cf1aea13743e68d730c963f14ac091568077001416e827b1ac5004e00280bd0216358c16f8d6705b635841708d7705ba357c067806d1986003c6b58013100a55ac2018d70802702f40858d63001e35ac00282dd1abe55148d3400f800a0b7c6b382db1ac20b846bb82dd1abe54647a5400582ca02f4073806d1986003c0028cfb0a46149403d8d731aee357c18695bc800b003c0368131017a04440098d6d1ab600ec6b581651aae330c0618d5f000a20144188ff700ca3e2490c85970d2e4ea448b401382ca355c036852b0a52004a002cd5b0186357c0b28d5700da330c0c08131017a0444096800f007635ac073807d018e21b40028d691eba351c34b8597227a3e4448b40c3a34e05946ab806d198606040988d63025a02f407380d720ce2014406903910fe055c6b08ebf0186359a0abc80d10fe201445e81311ac604b4007803b1ad602f40738f3d1e961a5c6bb8d750e7a0c4c15787eb0daa1c3a098c00f019a05946ab80bd01ce035c0368cc3021e042ca9b8d6f1ab635dc291807b030235cc6af87cd24f6359a096c00f06da04b46af80cd02ca355c05e80e700da330c6848fe8825b0db401d8d6b019a05946ab80bd01ce01b466194e31aba01ec6b78cfb021e356c0c0906702ba406c1cb8805102221fc41881630b2e35d40988d770d5a04b46c581ad1ae504c605e807b1ade043c6b18cfb1ab600ec6b5873d0a623ebc6b985fb1acd01ee01d8d6b00da330c29185251ae635dc3568480807705946ab80bd00da1484297852d1ade33ec009cd77025a35ca008c34327e9003e0cb81651aae00ec162803b02de203443f8805116205946ab81df1ae6075c6ac800f0022357c03d80131ac602f40628cfb02620e2c1c981571ad606646ae81e51b2e35820f2c0bd01ce0b4c39f91b6833302f467d81651aae035406980c5196a06846b493c91ae1055e05e8cfb02ca355c0ef8d7303ae35640368cc3196a12048d58a64826302f401d816f100a40e40b28d5703ae356400780111abe01ec0098d6301ce035c0368cc3018a365c6b091a701870834870403b801e00446af807b0026358c0b28d57017a039c0368cc300d2400c01d8005008601048058d691aba0db40f4407b818a026c04c829b1ac1004600781651aae02f407380d700da330c06281311aba082c0cc880520723fdc12a836d1aca004403d8d6321c23584061842b1ab6401404c829a818701b466181311aba082c05e80e701ae003c0cc88051fee09541b68011207201ec6b190e11ac2095c0b28d57018648948dd81d71ab100460b28d57026235741058199100a3fdc12a8d65001e02f4073806d198601a40c081571ab623ec2158010833304c46ae806d198601040b280bd01ce342403e413182ca01b46618d090261004604d80990022) (ReplayFast.packedGroup 6 0x1d2a38bc10500e206ac10081ff0822501c70687710e2d2e2e1288a27027a29025c3c1050336014c1008b87280d292e30e8c26948f186c96145c59716171452585c3148d17162e285dd17492e2e5228b910ba22e7a5c3c5870295021e097808700712dfe292907c96f73cd439e8ee096eb1f449b587d296e748643ce85b696d300fc078818700f92d3604d82db204d130e4c7909d27890e96702840f074a130a594c7db276d2c8e3cd86331ce5298e04682828d77123435d4a018c222dfa2a1c799089e280425743eb87d6298c3c543eb87d60fbc3dd854315271e64547c63707ed150e2a1931115261eec0b58a8e9637060c66a4a938a861e846f08b1b0c6e2a4a58dc54307de16ec88c832715eb1eeca044a938f76195c2db855f0b0245c22a1ca9302d61e843dd87c10c6e1f4c84488751bc210646c78d0123fa16ec7bf94510a8640543788f4d0e6d2bc601a802502a12ade00e802700e22ada55fc05302a12a5e54b884e95773d9c99f85b8956f05440d24aa1801e3c12121c0990bee14a46a94237846e090c01c431181ee0c4471181f2952f20d44334a938f762a3e1f78a858c6e2a0e6c781ff0cb5290e5e78b0c945328a455f8139026e2dea514ca81145204f45214a738afe16da531c3eb140d185630a861d16510f2e1fa83ca8d972da43654a5f8c3629ea2dac57f0b6929663bb834d25b9281e2bf87bf0f7618f419e8a2f140d16d62da8600947f15fc31e8e890f3230ea172c2e905ca3a922dac57f02a646b42da4a2f98da1802503c57f1d1252f494a4a05a35a054a3b6c7730eda1de4ad34a0395ea2cc2500c64119fd27c6093817693df1ddc3b987791b9646a4a2086b290d3073c434470f8ce61c3a17bc24905ed16860e785a093db14b4aca49d381f253323b5c76b2931270e04d8fe2933703cc83449918a4a42c2461c8c31119263e2938dbc930b1434a98476989ba550a190c7690641094e087825292f31484ad742558c8a095218fc7db063d15be052856e80cb043c0324977875651b210cc21927f9250e0749428926b00f4a234933832a505a498c79d27d924be0bf93cc923316649e5490f837a4f02486c6f52769143e3ee850e92131bdc8aa49078f32521247ecfad192523ce3d08d0a91d301c49c448e7822a437a46cc34d2655234637a8c729187259497e4085831a021245cc02121c922763c093348b831b842e048998fb64b6a44bc6eb0de2150c78a489387ce4b12440cdb1051521f607f91ce90ef138488d48718bfa4baa436c05f1f7921a607594a490cf075ca1c4865856650ea431c06b03ba20920ccc0730146085408e805f00720be43da91e507aa434c0cc817090c3139c8c8824508f9217e03980a11e91211e17d86e723c920e60769019015512f625e94ce906f1dc476d482183c238420d0c1a113e2132426084bb1a7906860d0882109aa13346a148219e22136c69d41a183423c4a190c76f0eee0c8240ec44f1ffd11ee23d888c90330fd43eb481187561a7e3ef869e901b1beca3f47f38c7e45423f6c4f1220e13ba3ebc33f0f191f2e13182670e6d1f263cd91e70692105492747b19a4a1ea23c1c267252506860d08f20892f363c2b5865684a714e4ad6416381d200f403e8805106222c404b806903be14b468385a32006005c0b18253092d1d7683f90d08e97039431f872f0c0a18048ca87710eea499493687d7244a1bca38bc0e50c7e1cbc937463b8c761404072470f8e5246f437986f91e591ba63cd933c8dcb0b5c16783eb28811b8637085cd14e51b8637085d10bba2fda370ca5d0b86297a36fd4810eb51b661d783a702991b460ac8e328d8b39e470981811a310f1e75283c71d551b0614186ab85fa09b2354c3630ee61ec2352c40f05251a7e26187d28d27102c26192648d0b07dc2f042bb8dee0aea326c7df07ce51aa316c33f123918ae0248471283602b21abc22d11d6220c1ab86848c4f030c35945fb98a2186463c45f5a5ea300c2348c328bc30cb422145d783a207ba2e4c189223d16ae0c48cce8b43061c9e8459f8eee0d341a58e5524c1152e08593d48a1f1e5c31c850b8e661f3a27ec6bf0f0a40ba27bce611cb605b46bd44c38fbe10fc21e936b0fa1124e6f58de31b7e338c6e88b731bad124605382b31b3112368bc84ac8903008c019814a88f70bf420d446781ae07fa22dc061226d110655d8441027204f451f444194f604dc5ba440581fe02e2201c3b51c41100629686490b32123ca4f85e687ff1e5c3e943f7a1e61f4a1e7c5330a090e5e29486490c490a6608b8298872714a4673438b84d2148492e4389840a035c20d438781a608121c2c123250d0dfe31a86590a6a16ea1bec341240a35fa1a9c0591f4d0c868bc84b0801f003c36283210d9a1b1c65243218d8a32a433f86c50d810af615e8684863f1c6c3e8431b87ea079c4f243158fb60c7a186d37d0ce247cc72a923e86071c7c89f42f7a95a3f42175c3ed24250b76335847a85a70d041d4814706cd0a061a083a9240109563c3825521120a02162ce59038a376a14dc4a324ed09ae02f80550349097634787c122d5096e1a083a9111d09661f8824128a5095612c872104aa096c12e826b0f150a4e1f6834127ca0e94823843c84d71ccc39a87890f060a4c1358991131e2e845c38637094616ec2d9874f0b063d2415690d084d7)) (q (ReplayFast.packedGroup 6 0xdc42ea86d1137a13b423187ae8da301dc03980750d6e49f4777947918e6491435a870300ce01c43688705261626ca2eacc73142e1b444fc437180ea01cc03b8eef28f21adc93e92450052252c1b885d5131a267470543719d223a1436483711325252e0398959132e27ec2e893a28f5f0b040b187970d06257c382c07700e601d435b927d1dde51e463992450d6a1c0c36889f5133a31a2368c9a3005201cc2ea87ab12521ffc3a187470d92107c4a986d113251a0e1608797248a1ebc0338a8b137d175601485d1077f170c4a5435b84923b7a160c0df13a218644f1416381be019c4b2816282cb149c76e4163939e26e2070c07300e22cec674817f19b1037e06f87af19b9037e014816300ce1e14341816512be1b0c3d4892d1146037c4a389b7058209ec12280e112e10b06361807500e23b7c14382c1137503864d1807300e20c2c6768ce481bf1e144d1868302ca257c36187a912521ffc07080d500ee01c427785471e7e0d6c06f856d0e861c0c65490890ba227d206fc6830f0a05944af89a30d861ea449487ff00e201dc27785471e7e0d6c03b807113461e1436187a912521ffc27785471e7e037c4ba861912e5037e03b869701c2037c0398be328c61cdc93e8cd519510d6e361802900ea01c44a9893d17c609144ab828705830c1416041658f0a00a41ad89230f560efc2ea8165139a178c4a543bf8f0a0d6c49187ab00520efc4a3435b8d0600a4033888313021c144a389b70df61a547b0822712fa0d6c09d91b0930300a44c0894702ca491a4c0c0291346035403b8981236205944e682070bc607ac70a8e8d0d3a3a424c0d39302ca4a0a4afc99f13cd1a0e7a0892311d6198c35f867f0d06118c4d8870580ee01c427643bf8bba46c2014c163075e00a2160c785058100a6033802913590b0638287b080530b04113895f19a2058c1dc83bf13b200a44f089e91302279c3648760805300740b183b9058200a4668895f13b2093c13d8c37272d27660b183b9077e089c4ec81652301276603b807513ce27a44c087610d8652ac4f142c182c601cc0388027003a0b041dc93a493ab1b0c50544258d921af450a42c183c6273c4af8cd102c601d403889e707720efc4f484250d921b0c14389e113c602f4160442593d21e244d180750f5224b44518425060a517a4e7c07700e213bc2af9396933f18644ea499d8d9249144fa498b8c6e1e2a4afc61b0c32257a1b8c07500e639f41b88e0893131f7497341658abe49620b1c1651312058c4a548379292187449d4163a72e262c4c489d9106e058a4c5c07100e6069c55b89891346037c06a8981196a262c67789cf19860fd44cf8cf513392ade0398355156d267e03b80731c5238ac2cc8e2c931332bc656816519e6184c4e689a300ea01cc03881a703c6339c0b185c319c638ac75a83711311058e6338cdb0f0201c403981a7134601dc0b183f319e216ec9d083f5133e1f7473987d507fe3b4c7848771018a33de8c7860099e30fcc4d180df01aa33c44c683f5133e33d68d98ed299e30fcc8b1416382ca52cc03b807500e601c46778e271dce3aac696947d09de36a488c81631dd533be3c094b301be106c7c783e900ee01c4015801d09de13b47b2868b0909339e65a8cda99c7170c8254cdf83aa07ba66dc073156d0596039807119b6059266eccad13d1336e06a917a99ab17742e889d899a3262c4c4c6191311332e039807102f9330e4e7807700ea50741b8859d1d69273e03989cf1c4e16747744cad8c3625ba4e7c07700ea01cc66149b1939e32b44d84cc3a83a38c241bc07300ea20dc03b8637242132d63cd9248995f1df49cb4ca980ee01d46c045d580ee01c42ea84ef0abe2732652c3f319491a8633186a0994b01d403994749937151c64bc7050e85325603b80731e6e3cac2ce8e44992718dc68049a580ee01d4339872924cd268e4d286191345323e3bd83db2869321e1f3840b256a1a4a639c7870f122632635d3690d3d1a161dd868498cf01c403981a498c71bac37882fb28691c1e17c876c8a931c1c2a4874298b314444854c518e761d047724c4d9d1639b40de8df0989702840724c458a76516c7c44c41a4de106a2fcc5f90a7a4cfa5d0c64b17411c5660894f30e2930ee29784948e2b1494170873f0e290b2628f85110aa20b240574c1998322c5a61bc6fd2011084e938935c83cb084c0f24c3580de14bc8124c258b221002610c1b9025d2f5e2bb8bd688eb1644026847498371f749c145878ef616162c385850071306657e8c178c3a30ca608c5250e7e1552607c10b085a0cd2603c7dd1ce64dd432d412d825a14fc8f44bf983f204425fbc90f26a22da23acc1850eb12f3e1f88e3e97973cb47ec839a94eb170c53a46158c2a2c1c30b8c4a979314fc9ce487981f6133c43c4bb581463c725d3c099217d2e962cd88669743147c07c81b321cd2e7e1eb94bc9727102c1f383dc969717642ea8b4a970f01c4029946e96ab187430c8aee954f17342ec8b548e2f015c24245f58b8e2a8219cc5f518a1036e5548619154d021e0d58b8700e21c5c0ca833901b60be41808b9f17261dd40434b938e2e0ce417c830117261bb43dc86f51741291e52392aa9743038c0498633092d2e7e33c85030de52e4e19c810508220812043c7770cf6021a19cc10500e20ce403880dd0a02) (q (ReplayFast.packedGroup 6 0xc7406349d1820202e200ec01d1769273e00e8c4a939b00746354587803a161a2c2c01d0b0926fe00e8c86937b00746034213803a084a436c01d10d926ee00e8b74846f007411b4893803a224a44bc01d112d26e600e8a588e9700743a5463b803a18ea4dbc01d292d1a7e00e869e8d27007434946df803a1b7a343c01d0d0d167e00e859e936700749f5421f803a087a1c2c01d070926c600e8d48935b007498344f7803a13da1bec01d06f90c0e00e8302934b007480a49a3803a37624cfc01d27b9058600e8160933b00748714999803a47ca4cbc01d2169265600e937e93270074a1b498d803a4b2a4c3c01d290d260e00e9368930300749b7497d803a4dca4bdc01d202525d600e93d692e700749fb4971803a2e3a4b7c01d26d50c3600e830c92d700746d24965803a39a2204c01d0811221e00e888692bf0074604495d803a29824adc01d26050d3e00e834e92b3007472a4957803a426a4aac01d2131254e00e8cc4929f007480f494d803a474a4a5c01d23bd252600e91c4928f00747c14941803a451a49fc01d218508f600e823c847f007411f40e5803a039249ec01d1e9100e600e8038855b00741a183e90f32241c31b9163261a2dac1568d78827b04f409c8a36927719e4972489f86860ee490e46058c66501c5e386048cc319845aa8be8906f1c6c3ed906f0f9e1dc43b7879b0c06489448646618c361982408c71b0c66072c212906f0ee21e6c4869225280d200e8ca86048927124c60147c38ae61d8c51e94068f631e6c352461f867e0f2c1fa8803113e108c08d81c1035e20fc30f44978c660af424b87710c611ebe3cd82bc8e8f00743cb850f22711c3e30c8bee8e0b1e041a0848c8dc71dcc3bb83450dbb0c7c3da890c8d4b007420788108d071e6c352460984ce182217cc2f904461a0ca1840d5a2a6035448646db803a1e6c86291470f9d0e9600e879b07491b46a3386091ece1c3a341c771267e17e48ad46618c322bb22ead2070c01124e30c8bf2886f00742c293e30071109631987750ede180437181ca87ff0dc43bd435186a20d0c0a44371803a435215ec01d0c66383460381ca843b05140ae41eb8e524eaa0e5c633245d057600e931281c3007411c93030cf2161a06ac67927d102a637a8b2880ef49943b387710fbe102c1ff87d507ce33dc7874075877610ea039c633270101c61ec81b880571f9495c4029823a05c2013d32902e1007600e921f0051007610e801d12764e9c10e8075003a24ec680862f129d007610e8027003a00ac01483b30296332a015c071043a00ac0148323127601dc00e802702920354803895d000a02a44a44071805600a400e8027043a0524039807112ba05f4249843701c101de00e8027043a05240158029064625ec49e84930bba25d203ac15d003a009c10e80750292332c0ae8077043a01d40149241129a1e1c4a081eb0395057610e815d106d072e49f833712ba3f1a0aec07700520eac639802b086e0074013821d00ea05240ae81cb131905760398071039625ac4c1815d026e03820e5c5d1092501de00e8027043a01d40a480d5005600a4191900712b625ec4b78987026e19840024075805600a4197821d00ee01d403983b30baa004c7b48fa11dde072c4ad8a1913fa26645088dcf02b210942168ca51c69072e015802907660fb42ea836b00ea01dc7d08eef234a089c7b4801318e60dc40e5842d1dda32944c990ed1329072e0158029064608741828dcf284624f44a989550cc60af468f81cb1ba5198605489d68bab0874013801d0295124e014807300e205f421b8cf8843b00a40398071043a4e5a1b8c24900520cbc249837113aa124e35f86c91425109e1da83ed077f1fa40fd843e86e300a41978249141d00ae015802900ea01c41dd828a805701d4038828b19ba52cc1b8939700ee01c42768075050e00ac00e84850efe1a2c4ae801d004e053c01487e900ea01cc03887c30866109c2498c9303d50dc6014807500e20ecc14542c182763f2210ec1fb272907ae66a83bf1299038659d8b1b01c105961a18b9282c71cdc3e740df8a42123a033c5ef035d00a60b180df0052019c03b807500e601c416086b50e0626943cb92450d6e49f4341816509de251c4de89b3137626dc2e887870d923d3c7218ec51aa21ec40ac80f304390596341807700e601d416081630f2e1adc93e89a5248a1ad4381806700e2151c1b8816503d617544d989f913ea2674276874308c64bca2eac02900ee01c43c385d5128e255c9c889528bab151c0338f4712521ffc3a186c9151626da0f5c02901aa25644fd81eb0ba207fc9d8416586e21a0c03b807300ea0b0406f81630f2e1adc93e8661134a491435a87030052019c03885d502ca26f44fd8a1709da3d1c2e89427124639047618f251e5e23fc0ac942b0dba4084850416586e200a40b182c10f2e491403b807300ea1adc93e86830baa1b440b2899c8da301cc0388f371c8a06146aa41658052058c16080df0f2e491403b807300ea1adc93e868306e217542a38661134a1ad4381806700e232547a385d10d92248c4948d4f1d863c9450688ff0ffe1b6c0b287468bab25644a689530d9232520f5c1e30052268c4ac81eb270227321b8c5470d0601dc03980750582058c3cb86b724fa269492286b50e063bbc014806701aa01c48b287cd28f2) (ReplayFast.packedGroup 6 0x297c512422d9a6a37a40c38e8080272584009822d14061e6ca658a8b0e1e157c343875512e202443f64aeb98c218346454abd9f663212545ca03002625844c386370c4d2a261988302950f2cec5438c5e94f72cac52dcc2d1621295e52b8c610ba229ea52bc5dd0b862a2251dc55f0fca3ee48fd8fcd220d28e630d8a278c322c0a510cc2f16251c3e5108a270d8e2ff4363870e944f08b41d48a218d9a08b435f8bff0c322fc2501ca03164a280c11686bf13c5280e5b7822d0d7e279e309948293c7312430c8c6e9257018424248d38d8e4b3a111c2230ddd22e6966905f09e1200620c85638ab6158c0724369990a0da23e4c7c11b39104e20980e48f6f0e6c1cf84130e9d0ca63db83288ec70d041c18171023a0d92365c6b50d6615049c346b98c1a184c5e146278fca363a116c013045a0cf698887db0e420cf43c5459580c630aa116c22d002515d62ba8a390ba22dc22bac5c30bba28ea1b9ce6516650b161938c36846f5254510422d84ce1e7c4b087211ce2223420c86b30d6a19d42a084ad25ee03920c7cc0d2591004e0098af713cd01d63098ca280271e8c00982370d921afc63e8619189d004e0c780750026099c3cf82370d922c6c3c08341074e096445c839b073e50640b880270066047433987b5045a186c5df422d858a186c5af82911901063e03a89e7046e1b343d1822d075e099c3cf8b2912c2189c365878106820b4c4d88a8a80eb08dc36489e715721b341aa818f0f920dcc605807505810dce0c78013046e1b244f38ab906e604dc3e485d10d9215d47e48bbe86e70dcc11b86c90026186c53f4373831e279c11b86cd045b01d4330418f93ce08dc36486cd031e302c3138a8d0ec61b241b98a8c831f08dc36486cd0026234c53a823713ce004c36686c911a62ae42ca861b045229fc495892d026e079c40088a30d72414c211818f045e08b416f925491a7189c4f1401384ce1e7c11b86c912c2295c1d58b1f11a6280c55e93010025234e52d82370d92234c2e88a2691a7296c11b86c911a6289a52dca5713ce08dc36687a3238601d603a89610a1e27ea52bc2370d92295c58f47638bba31921b9cab918ca04ec3d586b91f8e248c340876306e5295e11b86c912c22d545018aeb144e3d1c49688a314ae2af41d38aed07e610841828a5b224d295e3648a270ba2234e2ba8b168b2b295c5ee85758aea04ec3c382291246234c2ca86b896ab08dc364862714052c8670285451e150f962078e051e1610ec1f2854505ea039258dc61b16f10b066328b7d151a0b045e045958d0216524f3c9e7046d09c68b1841904e12c160fc899c846f08dc5e98af78f422a464b087d98c6e0f82251c4a322c618dc92985bb07224d3211bc5fb0d8608dc58d449992c207ec03a893d23f63ee432c91690932441a03ac40d063a01d211bcbd312c2143c3ec8237081e0394500c1fd07cb0eac196843a846f2f4c5828af7046e18245e986cf0cc22c143cf87d904ce0f942878b0112c22d545488a0106820e9c1cd839f0dd2296ca0c811d224e0a24059894f1b052a463c38a9087cb0d2420a83a3283205c41f28033246d2a46548936d0c222f12580cb210c1e2c0211bc6cf0cc22f4c3ec87dd046d27ee3ee893d13f508de3cf896104ce4c041d780931652449c1448237066a3db42b0865e841f101c1074b558ba22a4259dc5d10b8629e21bec79f04ce0ebc594878105a60df2596cae70c222f92548c61115212cae30d92c08c4f4c04133879f12c20ebc049912705122ca44ad82371cd606a47b682f305ea189a594c34d26b50f863ee83e096372f4c3d78c9d0f46183c6274b058f3e0af257bcc890c1e30e2576c26707321e7c60694a3094605c23e4c40707562c123c8c79b082a1e443e448b99f1e091c12c83e90f020d244b0879f04ce0e7c45c815d136245e49a64a5b89424c04133879f011602444ae839b073e10643a744a189421ccc93b40138682004c52d8ab7823a0e7a545d34d22f22f42539c8d92679298612f823905110b4e12382d294b7256c9f243a994b631d211ec3f106824d1c1d4823d06c5296e30d8b2c94b30e1459549ad8b0226b251ec1fd0bc128de08f814a931b10244c64a1d8776282a50cc343076648720bdc17b1c8d285e19790830ea928561f6947280eb07ec03a4a138c5e29ca508c7e50cb5283e0a9857f235e4d145b985ba858317741604a0d87662f3a505c7e91c39241618589048e5b11f4230472b8e561cb4072431fa4960e8a06ac7db0e361bd406a831e85f3287430e8a5a81ab0be406a49d5a8861f42063c0c713a927f634289cc93f751ec07249f98fba18cc541479181c21e424fac1e719c927a6013839893cf1b2430a431986320c9407249e38c3a2fca4f0cd150fa927665fa861d15ed275e06c81fe93771f7c21689ba937b0dc4379464192c2260a285c7990c82142a477c8ef18291f6620c8c1a8f1f1e3c4de87d891df182c609474b85120a1402b810701291aee142955b051119363ba87790d750f864de87ce874b04f4477426b89020da20b2c40b07c20f9c1da81650f321a7a0b2c40b07c20f9c1a183a502ca3b4c1da8403244e193495387e1057e09ac10a82ef03ee05140628039054e140c3a549d587661934953832d0401265e1968996818f031c03bc63300ed031e2058ed302ca0d0c1d9864d243a)))) (q (q (ReplayFast.packedGroup 6 0xe8a045c075074e004c1248b250f821eec24c820280eb185403a879b002625841c780b70fba1a340458245049608ec13d80c3032e0fcc20c8415127a0b0413882f9120208a449688a30846078c32e863901ca024405d811084e318cc0e5858523b618020cbc79b016e39cc31980130d1a18541d140c38f361dfc1d58b21081e3c2c0cb87cb0185022e05b879b0026258413d8271011610541bd838307021bfca31830d0eea0af436c8c20870301d430a838f002602dc346808b082a09c41d582c104f6258420c893d05f20e0404880e50c72275c32c42f987e60c14607936705f10c7e3ba8633145e072a045c01304f602dc34687dd071e185403a879b0fa2275417d82f501ae098c143808b063e0b041f28ffb059d0c7e3cd8e730c660d2418f8c8287cb02dc3cd8e730c66004c13d868d0fba18544ea80d704c61f4417a82870116401c17d8d9127e618643078b5687472bf464c86c3183109c600980b70d1a0e3c30a80750f3609c420a82bd029a0b046f484410d86094453542c18f4a295c3618a7505810be6480842111422494114c2290dca1eaa13dc6db016d09c63ee879b1ce61f444ea86390f961a3a05bc0b7040718542ca40c38186009a0cbc79b12c20e641ce826313721ee44ea40b7802618541c783a30496091403a87a303ca1e6c3bf89610e721bec3ed86a504e2479439282030f9a25c434380e7101a121c25989b7016e04240cb837b087208b699992ce832f3c0c76c8ef91d9a3a046d6852d03aa01bc0cb420380260e8c12286a523ca1f6c30a838f07ca2584101827b090e158c30a88d313c5080e3ed879b00ea004c352824b048a1dfc38782f90f46079410180bb04590be64b0859f073609bc2b18486845b0be46f4822d145609f474b470fa0f2321408e935487cb1e6c4b083ab0fbe103c70283e513aa0cbc243894908750f961d580d704020f921d1c61507461652372c78515d51a3e17a82848747004c4b086fb0fb609c439283a312e21a1c243810907010e8e00986fb04e21c9474a87770d4a1f6c1c7807512c21a3c37283a31cee1a1c40643a38fb61e6c1d18275101a25c2372c0130df63a5434787db0f361ddc138867125a601d43d1838f03ca18543bf935711fa3eb402b805d02e20e8c39b82750dca1c3a39bc0130df63a54347877704e21a943ed879b12c20e8c13a8487059e36444be8cf914661b1c516468f8fb61266138896114ee25c21d7d2f116a50e3e30a8075002625841d7838f0fba1a3439b809309321a3c20c8415127a47ec7dc84792b0e45a44f047d382ce2ca413981a48e6f0e3c36dc6150f360af4576468d8fba1e6c4b086a5299616f62de80e48cdf18e4072438f802618541d7838f0cde092c11d868d0b291a3e3cd89d50fa2098c17a828a8d1b1e6c4b086fb0fb6167c52f816716520e741378801090d19be30a80130cde16521c7c615002616541d7879b12c21bec3ed82710cde092c1c7899902ce2ca49aa826f04e6121c4db81a6871f19bc37d82710e4a19c43ed83af0f361dfc4b092610d1a0e3c4d1468d869a28921c7c38f0e4a25844b8868725c10e3e1378273071e121c84181a68cdf1bec13887250d4a1f6c1d7896114ee039230ac01323ea1cd43cd826712c219ac03a877f25621f7433780270c2a4a6c49e94790f9a195a30ac0130f364ac44b08995057a1852337c01323ea1cd43998961256203943cd826724862654335877f075e07e404686bb11b2449c58f891b26024d9c30ac66115fa1b3c60c4505a77244b439785048b0332140a545438cd6490c22791f084e31f6c4b087510db61d4a03ac07512c209c42c085430b2b279c30a4381851a0e04143458180ea004c4b087db120e1a9407283311019150e03a88f9002501d60098a8b0b2a160403a87dd22c6422414f86370a86106433787370a724a044eb865c8cdf1f744b08907130e16f63438565090d01d62c080130b2a1dfc4b085bd0cde092c11d86890426257422780748cdf004c3e9868f0cde1a323e9c7b90a8601d675080748d1b004c545879b240e4cec34647278b06280a346d3db00e916f600986fb240e16542c087db0a8624c472d45818b2a160401a85bd0b2a16042c1868d00261ee43938a8b0fa516063cd89610fb21e6c4b080130b2a2a2c2c08b1f0d221dd499d93db0f1516062ca801315161a3439387b90b021f4e3e989318c7a1e2a3e9c79b0fa6396c3e784192a5116f6844863722e616f2346c0130d1a1a544b0866f163e16543ba8a028e4f1e6c4b086fb0fb6241c969926124b61a1c3bb866f13321d4c998816d0b7a1f349af46a588321c9c4ee459580261dfc335932312c226543cd8a8b04ce47d405e924312621cd458d8b1f0f721f0496b847f0d4a4a5c2ca93db00ca3db43c586370cb9097616983af12c209244f9825d028a2662599c7c106192c96124945293cf1b0c4f1c9e713c52a2e3d0877f12c219b437b8edf12122a2ca31867111df2c7c4cf89a308a60d24631407580ea1b0c36794b680eb23bc3638074963f092c11d80389637258493f8671049600e2588c43f0cb6250432f4b038c62141a03ac07518f92bde33086c7185d2bb63308afd0d8e3262545c77f0cda4c8a52fc96112b226643464a2582ce0e7c1398c850349280e3d093628fdb068c0d2808d04091c3e15382ef01ae2fea17cc2f90d8e) (ReplayFast.packedGroup 6 0xa6c04581110cea0d0c90a821d04e21e1c3c4820b174509c606182710cc21e9c49487ff17a62b9413d86170c26153c79f8aa884f7030c3d3892d114629b413d861b21de2c9a13dcb5913ea2c3a138c7a30b8d0446045879705361984088826104e20b8c13d931716ed0b8e13d87dd0c8a05e406187890f4e248c44883c915ae0cfc17186690f4e248c3328c470a0a2472171c33f01861e243d3892d1146248444589290ffe248c44888851a3a0fd41e5830b28160dd404d84210382073c55782e3061e152488742718fba198406185cd0bb22e443c48b61154e0c2c3d4420b8c2e2b1a088c08b0f2e0a6c33080c304c21b8415e8111175609c41058b850cce2e0a105c7dd041618345c88a4508722cf2088c7970fba1a5c06187890f4e2484445811115ae0ebc305860d17b510e61858f4684171f7412a8b3f06161e9a088c7890f4e248c47f892102222cb43328f4f188e478c236820b0c222b8c56885770c59082e3c48be1176229544d3833f0c5a15ec10543af81861e243d3892d114624844458923112210e41858b4682231e243d389211116248c448811106162a8c3088b44861724b445189290ffe0c2c712874481170ebc1dc808b09460fb44b087df0a161dfa045d2150115128e3cb8a9104c10ebe3cb83af07da0ecc4b086930e1e128651f878a875f0a6c1d7867506370c6c3c543af85360ba43d185d301860aac76b83af063718f4507429b86360d043cf83a704ce0e6c980840f0536024c1698b2914c252c401c429b85360c6c1a0879f074e099c1cd84a108320e7c25b835501861e8ca0c87630dd239dc3dd811d0122449c087810b094639d46fe8e91124e3542251c65f03c90a6e18d83410f3e0e9c133839b05361f3425183410f3e0e9c133839f07361054502878a8c17323454a881917cd0ebe30583ae85571fac15582a90cee1b1a305c60b17360a4435c460b98860a445dc860b17750c6e18d86d99bf24ac218dc31b256219d61f49314843b0ee410e8037006a009433a83e906863e3c7d592150f021e5c2c381b68637098418d83b901261f74287896113f609949c182f305150c6e3cb831a8cd32ba430d8bda8a0b162c5eb8bd488731e24088888507ea0dd4482842084f71f7413d43c98db210e218dc0c306f6178411487890f52248c494892111221ffc445831b0e061d0c3a2854710ea28c40888b408637072c160c2c114d60c6c56b43798772257c3d242e98fba2a4a130c6970186080e101878b15ca2b643c485ef07ea0cfc3d489e512462484448888b07920f2c2828374844b00e44ad8224822304441e583f51a3a070455587d71435089613082251eaa1aca12bcc5116f5082e44581590f1a0de410582e904ae21743f786690af21d923d5c3b924111b1e3cb86c68f4b25cc019815c8eff1f7c3cc89fc8937024c8fd849b09091cde31b86588e6b092438a83b906ce0d8c0a28b328e1f1f7438747158eee0d141a3895925c50bde7b48fd105ee12041a389588e1f0ecc0cb46ff87660fb43c082410646286490e89ef05a11b9601a8506832f1e5c28781968db72e742ee8a488db3186c5658b2f155a2c745738adb0b86044210ec3b907d208743f046cf877207ec76742eb848e051c17546718c6e458c2158658875318741d486708d9b2c0430e8c3e8d8f1cd435942dd8fd24132125c24b05b91b0e2e18b1c8d1f29d463285dd15191a363cb82bc8ce32cd435f8b308187030c958825d0d8611043cb8615857a17ee57e82c10c3a184461445e18bc24a8c58a45e18c36187461842c195fa290a12ec25d058116f62ac85611306306c49e459f87de0c8c50e45958a6e14e462043a98d861b241d44585a2c647b48444563835204740d3455b8ab6296c36482c08ab709743648b2a8a0b34841bb81d70382046ca1e885c899717dc5fb449989de13c424e8484891b0f0444043818ab61c943aa40c381860e0437d889912c24ac43439008870329ec1c0848c887310e45de448d8d7e110651c8a2088732e5c63b8b5b06de2f62205d297284e13b21c0c3810186004c4b08383256108a6570861b0c322b7a101c20304510f9607d8714874714c441043818702030a135c34504d50e3e1f3898c87031c841c0888c870722342af888727f50e064b0832f0822158c3aa437b86f62e2430e8ac486f7186c30c8ac28187198436380c315ee289c589431f8ede0c7a19ec633173e39ca186cd311a66132c77b42f98fca25842de4271971a183c5d440c38cc2030c13886cf0583305c58b427b8c660fda138c6610d9e030c12ec61b0c322c1a11dca4b161508a69848b948187030c4b089948407186c56440c38cc21b3436780c30bf5065e34f89cd13021782061c0c30cc2065c3668797002625844618721111a39c43de86cb08fa0bf4101847b110e2f4a101c40b002625841978755129214dc85c92af266612347319120832f1b342e685d918bd044614888848187198436786cd0f3a258419e8c790c261f6465040b78fca1d4a045c3b90f020d0c7c787e10472091c0a289b114b101d62f285d914f1004e3cd80130efe258403a866d0dee3b7c48494630ce2092c0458035069a1dec2c3812926be10543da850481171bdc336877f11dd01d6009807504920e9c3cd834106ce097459287c11ec201840a5811d073a022c4b08615083212043dd849904e2)) (q (ReplayFast.packedGroup 6 0x31a47a882271f1e044430e8b5106de2eca088cdef06de2b52027c04f022107262e181c915f5013e00d804f046d07262378b1c826704440e492b10266006a0e4c11112c24ac4322801b0f1208a406187a9125a228c491889111d608dc53d85fb188e3d3c2f7822707723e3c1c186611cbe43bc30f821c826708ec11b411180964ac2027c3b905a1012e3c480c30f5224a43ff804a80370dcc958878901861ea449487ff0036012e12e85fb0c661f7434686571936110200dc0c30ec2089c958801b1d2a0c7c2fd401b846e030c02583730f121ea4491888302f2006c52d939b0d85012e114823705ae0dcc06181790c8a29ec3c487a91246220c7dd8761009624844458337281624b445188ff1122199462391e3009e3934115811116ba1874099861103920c4c2bc861f159e1fc41fc886b11820a5497792f923b90b5e5598229018608dc0bc8bd3203a013e3c48f4f188e013c3d4892311fe478c33289211116224444183371f7608ac5ae811128160e942bc857b2215056e1fd815b06ed08ee0088249047628ec969801f006211fa168c3f10dfa2f3c44f8241064e48740a382d705a23fea234c63324e90e0e1c18a3a847726cc12487771d2908de11b823b084617742f185d118ba2c2c308846888db0fc43c090dc88d327e42e7401b8f121ea449188831f761d84025892111160cdca0588ff0cca478c634822b08d2186c48e81330c3a184422587f5003615f445785cd08e111a602587a9124623fc33291e318d208ac48e811908964424667432b8ee239ca168c6fd01ae0cac3b682d085c7111c1714461957a052a21ccb8b04a229fa088cf4312421e2419b8110847708ec211c96107924ac2210c3c901ba16121d2d2bd0627013c8f186650f120cdc7dd822b16ba502c22581190fee1fd4437857d0be217cc98d91dd07960b9c14a413d827a0e94558423b84760dea178c2f104d908ee189823b0c36186457d4313862608de11b86190c36287a189c0c302b205d4721430b81c60c4a0b2c0e90615031e0b280c687931e643ec40fb81f630421d7c0e910c905a6291816884f703e413d427981f209e21cbc2f3181d0e2e086916486fb0f543834375871a27c21b4c21528950d4e1ec8f30867f147ca62433d806a23ca194c3411b910c96297949286370b845bf431381ba25d2185c04922bd0c160ed93e685d300fc47342e3898a0e2a160c30509210ac60ea83968533062c14c403b83aa00ea0b4c1d502d10aae52b8a9c84f714848a1427983aa41b213ac09d27a509c695a93d884c30d644c9422596922d2c2ef8b5884070ecc335824925c63da40f3c061228905cea028173068e3e82045c08b0b861774527408b949a17445db4011811600441dc921d0ee64ac413085fa817b11843b886b68023079c04583f10482080c0088343242a1e049588797017a1f742879299127a03941928091050e08940a5806109e108960918e5104e1079e04582410406004450c8259017a030c112832703cd089604582410406004450c834304b20fc405e82250dfa0b5c8e5805906a60a1c0a5875502460ca2112c0110186079e3308225018629ec958822906f609742f0916321121e24877866507e61c0c47689e515f2079c53442258f46198423e94050b82390c78d837b04f611ac2348a6902b2309a101c08b04820fc43c082030dfe0ecc5068c5506461ee44f78e4b016a110a101c08b04b21a5c061820301160964061868d044909c653284ea84c31de419e94068497435c495422592020b041bd412988d611a4534408b811619ac12492e324fe1ee43e08b2502520ee47c793ef06d608949bc8031089e38f412586850e662732125d24304ca38f4958873305d2039404681f91d9d08961dc822527e104a6045866b25c61e043cb81291ed2321412541298116092493f87c10cd64b8c09493f106d60d1c125c061029508963bc871526ca272a094c7970116092433592e30f0204a411283430022435c9bc422582521e5c045824924fe1f0459287b90cd64b8c33f835501861e8c15582250a8609d413c85c11f5a3b5c7518ee31aa205cc04d820d05b60ac4079804128b2390c118908510ae1fec42c87ad10f6201c494892d06260204a3287ff114615240c08863084508963cb8a8f063504a63cb808b049219ac3c0824b02521604008412981161e5c09482710cd64b8c23c824b049249fc3e087810e2a0da411241298116092493f87c1164a0982045c1290f3e0e9c133808b05c60b4c59487210d6625844d842e386820e9c3cf8267073e1c8473886a50d6a308c2a086cb25ee39da14dc961065e4abc1dc83ed053504a6045812907da0ecc4b0832f255e0a6e57f87211ce210444a487548253022c9588129242a221a13dd2e90c322e3461c815914dd04a604592b1262204a210ec46b08d22eca094c7210f2e39c423d896107061b2a045c08b04b904463328c690b161d92045c29b0f2e022c1a08267074e0e6c20c811125621f742878129043a09c670689ca843b0e9c133834107361e041be80e50c9a1f346c7420b8b9a176415e8b0b0c22316a094c7970116044414d92b106820e9c133839f01861e8c3749419023a04a49019407044e17042f08afd1c1e296a088c08b06821e5c1d382670736103c44781110fba2a12088c08b06820e9c133879707361054250408b8db2) (q (ReplayFast.packedGroup 6 0x72212bc31d07660fb41b58e2125620dbc4b087730ef21fa4007843f1fd616e407284ab04ad080e3c0828d00be0d7411c82030d4e0a2a135c3ed09d5095e7108289068a09b2120d2971b0e486211dcfeb26ee43420e4c65f0cb6043c3a685370ad506160e4818509be134c26c8d3c845b4ccc21889f70749086e65385db0bca2c62107c6f50eb5080e76389ad0071050e08a81431a2507260c281c909aa13346a641c99a82136c78c41978346472a0c2c3b5030a133c2688d50830b352c26b8f3282e750641cc410d85ae346205eca1504721fa41f681970d55003e1f68781021a0ecc0b9800f1c423e3c1b589610ef21dcc3bb834500a63e542c08b8725fe11bc16880bd030a072463184ff139907263dc86f708862c442fa418582e60ecc1f6800f06d61e04710877700a61dcc2c081851f12141413b8eee830b0ecc0078e21021a3e3c1a387790c0e1b4205ec00f02e6043437c90c9238d003e0b983b307da09f400794a107f5003e0b982411fbe09f41d9810d07da282c96783ed04fa0ecc50582d10b8e08ec12480bd001e36bc2b3847d1e663c6c28c84b91e4e362c12b8338817b0fb413e83b314160b442e3823b011a090411c824904e601544b083790ace11f405e8f8909b902f633980bd094e061410d8896830b10243da899d0de505ce08683ed0f0208b40e483b3051a092423e81730cc105f675a81851c2505ce08683b3041e07240b982470482080c0be81a084073e2425884b31b160c8401a80e30dd61bcc0a58369043505f61d98173287e0d7c11b417383920ecc146820f07da080c23e866104d6091c10783bd0b820fb4101810d0ce607241d981730f02068414586af053616040be429b83421ab41da825714e109ae10783ed04060ef42e083b30ace0dbc23e856b0a6a08dc33041c98766083c08683ed06460c7414d93e504d607247108f8f06d61ddc9a49145004a0b74175826d05110bf6ac4907b01d236aa175c3bd0b824ccc33042dd9f122d94379429b865e0ecc107824906ee1704550820f12c209bc18e832d065e043414d831301ca1cac35a84a707050a6e107837712c20cbc1d983ed05360aee3f48b10853719842b385c1049211f46c6426584ca1a6c34e8efc84cb3abc34c8eba841f0ecc1f6820f27ca100c1a282650fce0cbc14d83b084cb083c1d9828d05d6083c9f28403068a0d1c3bb83b31f1e0434191831d2692099423e828904da1984367856703423e2435686f284cb0aec4b5912c841f04341f68781041e08b63f3921a841f08e412482eb076604341f6820f14160a2c16e85c7045a122c4b081f706f200d417e821b04ca220479e82ff04fd09963958265237a13fc07242fd8cf20bf435580e50e56129c27f86b10ee21cb2116c3ed076608e416e8249224e08b216ec7e3075a0ef41f8420f84920bac1f6830d041e07ec2e3896106f2159c330832d120611ec5c0800f0945083e186826f076606a41ae820f0fd210bc2e38ecf049211e4116c00f097d083e1d98563063a0cb4120823905d604341f6843f1d9e083c3da822d05ba15ac29c89a501ba26f2116c3b303520d743c08249272a0fb421f8ecf072a116c11c82eb0ac60fdc18685c704590c4e2b5891b0a721ad2186c313259e0c4c2b383b3077a079c5c0830c8a0b282c95844dd9dfe3be425c8ef285af3abc2628eb284ff1bb437780a506e104361f682d704fe043495783b31f2a0daa1dacf1b1e2e137469f427f8a0a0b5c1f6810d04fe52848fc410d87660ed428282d7142a0cbc145810d0eaa142c48186608a171ab46c5410d821a08042ae8640870712b41c18f9a887b07f44b843b5a55e0b5a11dc3b50fce0fb413e823b1416110c21e808d1f7e1f841b289610ee6142c4b887548a1726dc50b80e30a6e3102282c2d707da522495844eb9c420d141d8436381d63fb215ace931b2a0ad475242d785ae1e8c1b185c1018612fe1d98f0489473c6c6a8933309a250fc79944a1806a00940a5449181ae0802245c3b51d9d0d8e16b83b501861e8c78283630b8d11be1f6846e82e70fb40b9829586820a5223dc31d04de039425386b504a6240a23cc79f21490afe15f92d888df041c1fdc7df08850fde1a087810e0a45e47c64005807e00f400243f185161aac21e43b781e207ca1d8c6c108790e96218848a8707150490641e783ce0e0c26e84cf1a5d0e0e69b84d11de90dbe3f48a3c861b0c341b7425784ae3ce4771873f1e650dbe69b8f01098a3bea16bc2d706de0e0c2e083b70ef90e0e1bb89d907660dbc1bb83ed07062584387438387da2a841248f69228a00940308053096208de11b8ef286ef0edc7bd436f87663dec584436387da0ed4505842705e61fa40fd93df0d9e09f4710877312c2065caad86390cb246d493742d785ae291c189c3ed076a282c3f483b10d5209f436742d796120b461da8f7a855b04342b6429586c60d9402f8f728477066c6fd42379a6a12fc77c41e79e0234cc26b8ef08393079c1b54133966e2aa2088c79b022218cc0e588030a7e141c30280350369044620a8b22809f1e6c0e5401b86f6178400d92b1018608a48b183f313ca078c6f0404b8fca1e6431b82ad07ed006e11b801b2562013c11d804a809f013c099801b0f1208a406187a9124608dc0e483b902210726475861b039104463c480c30f52248c4488a7b0cca) (ReplayFast.packedGroup 6 0x9fc3758f2d054201b43ed93e91a2a3f5a036ce010a021a1c53180e4809f3e3c70086f50fb61c6c063804f06ce051c0a2827f06e200e43da93490dd641bc3ab850322323d64480404f8ee61ddc36e402f81b600bc3048010805f013c06d82f1005e0fa4982402f805e036c3cd804f06460d0417887a30f0201b4011801f0042009433e815d0ef603842c484210f1501b601780db0f36013c191834105e21e8c063878100da11841b382270f1610843d1808b14fa2a1c5288a3505221a3a036c28101c208e4a29402f81b61e6c17882d302de095c17880db06461e6c0b7834102da013c00980c70f022f2c0b5808d005e00c404f80d301ba19f419a877b0b12096c2c283871112024c139806d044902360b580db05a60bc41a0816d0f36013c063808d006e08e412f83792406223c1cf87bb02ce064419a810f01b2197c3218162811b036c3cd878106820bc40b782d3007245e486b816b02da1e2c1f0863913f60394330808d045905be1a081450fa60d9a0b6c79b0832098c1cd416b8642036a027c32301b6004c1a082f10f02013c90a83e91f1e1f8411c82470f3610548f38f0d26be047c0b7827122f2079a027c0db06821e04027816b055624ec3d180db064608e41238281018e05b406981ff1bc21e2a0b6c7a301b60c8c11c824705021e6c1a087810426256c3ba816d131616da155c7a301b60c8c027816b044e004c543940305550a063cd82bd03ca174c31e857f1bba13da0b5c04f0646036c1a082f10f46031c90194530f7603840b58a850f1505ae3cd87a3150e294451a868f05561e14014839d07e61ff2070c79b057a281c0f2404f8646036c1a082f10f461e04169804f02d608e40708361028a0a0449d89cb02b90a0617880db06460b4c3d1804f02d608e4070814506821e044e5879b0536004c01c89a306e23f4c0f3839b0f6a1bcc3e683e10f15079e13983a509da1982070c79b06821e047df87c10fa6272c070416b85a61e6c1a087812406514c0a287c103ce0a0412d816b04be3cb4070827f014a1f347bf86f083cf1e6c4e5837101c21dec01b8f8082cf0e7c6f9828281c30dc401c8fd30dd61bc439882a4809f0b4c3cd8341018e1e0402782f70b8e079c16b80e1028a059c3f642d781260b4c1a080c70f02480ca2981450f820dc42c3803704be0a0c16b80d9021e12d42744291852223c2194c7a71e9e248c4759221193e183463d432381b60bc40098f0484af3e3c1f4921506821e043c8404f84ae013a190c3212562013e5918633009e10648ed88028643036c169825725610bde16983410f02281c49d8ddd06f1095e3cd83410f0218cc0278e0d084a200c2c38ebd04724d4a06dc0c701b60bc47c7823900364ac490a824705ee17ea06dca7b018e4ac406d82570bf61f7415e8a3f092e1dc4a0392272332394a189c7712332501a06dc0c701b629ea186c6f50fb61c6c0548751269200dc1e740d58fb61c6c06a87ce85ff20442fd42578fba1e8c5498a511462095c2e2808b0f120fd43fe40db845209742ad837b0f5a248c44880db0383070456a861d1765070630d861915a5036e3c48d1d07ea0f2c3fe81c101b50bde31992a1086d0bc695883b9018e27e42fd415788fa055a175c5bb0b8109ae63f861918ad095e3478b628477095c13541818662024c175823b051205140a3867b1e7a0602175c367068a08ea16ec091104607fc32f42d7a6960cd2168cedf08f90aee084856a853745e47c68c70824719e4091429585ea0cd2149c569210602340d4426b8abe126c51d42578126157c24c423b851a0bc414442378ede048a101c6bd153d06064ef830304fd055e9c2823682471bd446886ea818f1f7c341800f2562031c0498dff0d9d031e1d983ed12c24ac4063824702ae256c4af83650246047ca0385fa818f055c06383b307da2584958836f0e1e1f7c3c0836b18aa1dcc3bb83450d3e27345c383b10822165431c89bb0cb9055e1d9800f07da2584958836f030200d4012814b05ee2f3c1b2877302ae37e20c0c32f15fe0e044c141578cf200dc4e681810e5e13fc0ab4181937e1a7c4e687b50e5e13fc0c041e793b627ac50485bf13fd07260098b08830319e437940bd9a6e3a0c0c08e2e801f4ac405e800f07da0ecc1b781c9141607ec13e8277063a0dac6f9896106fe1aea0e4cd85012a014c1b540bd817a003c3d083b306824ac40e481e7073e0fb45058267065200d439341e787da282c14a41c9801e02f43d092b10fd2072421682928393072495840bd801e0ecc958820304d60fb43f4844303fa079c5058961017a32aa101c32f03cf095c95887e90766003c1f6896103ce282c221823b04060d943bc8773068e0d142dc87e90766003c1f6895b09520fc2101d2b103ce258412b805f07da0ecc50587e9088608ec0078239070a0fc43ce820283cf25840f3800f07664ac41f6836506de0c7412b834712b60a6c21682bb0e6d0a6e3b987790fd20fb4213843f01ca08ec25285b883cf4ac44b082570536079a15dc56b0a7242220f3c31d07da4ac41d9836f0492017c3f4800f084e10fc7f580e50c6a052c01a84830cc216ec48d81e684af4ac41d9800f04ae09ae4b08e210ee61de41f6836b0fd2110c1358feb0407080c2dc425787664ac44b08257085a0fb415d41c98fd20fb40e4429b87da10b43f481c98f02))))) (q (q (q (ReplayFast.packedGroup 6 0x248c48e89c515f22704448844b023218440e285710796004410e846b138e2db46149469063e2d44096831919c1022e01783a90022008c30c861d04ba0dec55a8229088225a44b1896717320f2419b875f045608bc6638f410cc62c2c2328517124624a44908749123a1ffc4458309061e15ec3a1815b0e123fc203ac02305fe006a011d2b1005e29ec011808b0b3e4f94009807481c300bc53d40bd881e1e6c05e8f0b07561cc4131816313d102f61d582670f0630340b8408b80460eac00993e5005e0a7c4bb81670f5a022c491407580ea0dca011c173005e156c0114075a8d200c609986192165008e01181730fd217ec05e84968047038403a80230b3e0044017812906e600c43d187a9124624a447f87ff0bf617bc0a984410bc212dc64b8e5714f61d7c1178cc70b1a44aa094c0230df20fbc2fd8f5f0ece0af2070c173157201d4011859f002210e436d928f16f217745204075805e29ec0b9801100461eb44918921111623fc44882af04ba0dcc220837b0ebe08ac11787850cc6331c791833728162d742b9844b023217ec3198077280e18040e081ab09e61f0c1fe8f1f079a395c85b4023804600440b9802f00ea04a40a281670c6e458c2088961127a1dac32c8981093e4bb492980e121a104a6330847d1dea12ec26684d51df63c0469b8535057501d6011802f00221eb44918075028a022e0a68de9144628ac1ab837280eb008c0b9802f0f462a82011c023077600440b9802f0f46053404581670ce21e648bf82250a72226c15e81b90cc211f403a821b0bca04a4626408b804605cc01787ad12521ffc2fd8633011508968b186710822258449e408b8e06022c2a3874304b9022e70687e926ce10cc0fe842b018e39cc38091c88047008c04586330bf5059e5188a8728d215d2045c7e90faa104421589610115008e3f48023065a0c7421489610cde1f52011c7a300460eec00890890b82059a0a9c5c10c5e054c8ce934524320baa0b3c14d02cd05ce2fd80c302e5083e10787530aca157438f80e482e705cc37e82c50b3e399c3b38cc10dc2284c317934502a505ce70686330fd205cc21e865a82e701dc18f86330fd21f3c3ea81730ee210440da8601006600d4152890d1605084e1e983528417004487c41e783b6090a0d0c2ed0745061607c95548303112419f4173a56649ba0b7d445091d05b62b0808f17f105ae07782c8805f00bc3cd8615256101b63d0806c82cf3b8c7518dfd1b5e0adc515416387561dbc3bb840f02da27520aec1fb0c45055e207879b0d3d051e02b84e708fd00be01792b0828b0eec0fd80931bfe3b3a017c02f1dbe17ec03b8633063e483434894271005048e008837282230b7c20f831081c3160c3cc8bde81ab13b406a40dd8df6402206dc4051d82197a06ac661045a45c40c28660818f1cc439780e4817b38342de80bc815302a400d40bd8c664d9c0fe8746817718cc6be40a98e5251dc4c4829d0835023629f87ce80230bc47b88010811724f432e404b8dca06d2011d2bf13a23f7c05c80bb050e035c011826c80830c4c15e4011948e4ac400880c704b2006c37c846c80631e142204011802200c40208b250f823d82020c0310f36004412483a724060d043c0806121ae010423f89610e690106018834100222c943c0879b21ae09241d3920300c201040b687bb0f82004c063847f0b02052c51b802d023a117c02582dd2561012e146804b11321a1a025cf6d017a29aa020c35b002100de02082688063004412480c7005f3b7c00d4011805e00c400887190dea45b44614031884600dc3cd803100961e8c0548661011a022a054c04b006e00c401782f125621e6c12383410f02157c11d846101523efc1378af4811b082c2e3408b8026022c04640a98f361ba47d98a72811b089c958808d0f0e1e1412a860d18c1023619486cc811704449584031806e514c3dd87c105e2480c025802f0f021e6c3528031120e29dc072801f08c24ac431b823b264100c63c0803706820bc4901879b0496012c017803109021184250802100a619f43bd85890fe612d4027c4ed045a1982018c2f1006e0d04901879b00620e7c0c98288806300dc1789203028a0b4c1a0804b0f02031c01794530f761f0453b879b04961a9412f829b011619840278111299600c4072404f94ee2fec13b804e811728ec9584031806219f4916404f8342013c7e090c50722069a036c17307bd013e032828c809700bc37a80370f361a9438d87db1c021f3c3a8894b256100de01782f10f46031c00d871b0fb61bd401b875100961f849589089005615742e086610966055a025c02f018e006c036804b04721e0406a808b009d012e063804a80db00dc01780c700360bc43c08f8f0dc60d9c25084810036012c027c6f50fb61c6c02780d50eae1dbc9a4890c8097380441b863f0d0e02a201bc037005e031c02592b0806f1e8c178802f018e006c03680370bf61bd406388110b8e0604054406d805e031c00d86f50fb61c6c1788781048e1d4403683e90fc24ac40a28f630aba159413f89531fad01b638d86f50fb61d4411c878100da0354027808b8ede048c186890c80db08e40368503024501b606388110e361bd43ed87511c02256c0a288370c7e44643d58292809f03541e78236806f00bc063801b0dea1c6c1788f8f009e008c01980370cf6) (ReplayFast.packedGroup 6 0x576292815c800704247598eb7000606163238eb48293095c0848eb301ce3ae449a874119ad000e75b80031d5e01c46ca81851cf2041407680911d6103b60828d19007a05240848eb30a46095c8ab810b1d4e041468c809700de0424759852304ae039c06c80d3196e14640e28c6d1d5a3a94228910d05b6141c36a80ed10d640a44378809103e40ac4a1803703b6384c0bc80631c9e04940e040ed85660b6c037829724560824749899f04ba03b40ed81df1c9e04947094185812e01bc0848eb30a46095c07381d50332061481381691a32041c75382298e823ae20ccc14902123acc2918257033234640838ea705be0b6c7558ea504b223244639023117e204c1148eb1089a14449e2839309f2168c72785ef1c260f640dd422982123acc07380d70dce07143288e93042a47941e882af07b2096c05841c58a322f242288eac83330424759852304ae039c0b488c90a3615420b4c03d04ae20240cc414980de0424759852304ae039c75d822b1d4e042c0838e791a320524758844d0a2215445d088c9118e097c45f81c482933aec1158ea7020e34640858e7900de095c0848eb3048605247e288c9118a202446f894302d205e436281870b2e08a20a4c22b1d4e042c73c81d5020e34640848eb30a46095c07380d90e160524756825f11c618a42f7910c84bf095c8118809187627b44a185971c2605e40c382288487346401e8e79012e04247598257007620140cc422b812e01bc0848eb30a46095c07380d9196e0b8439f80fb030a232446388c51cf2202440988fb01122e9c082803703be3aac7278d190122384c01e89431d62049411581790a324344a0c8ead072a516c7c5899e844b166475a4071820203f414540379a3200dc74940039d6e000c0388eb108ae08946ca81010485089675b800300e23ac422b82251a32041c121cea705c20b6c1218eba844b0424759852304be3a9c085822484bf095c12c88c904bb202449a422580e23ac406581091d66148c112880511be3d9c2f7862884b706fc72742259cf200f412b819880e30424759852304ae092446488c7101222fc40980711d4e040408581071b2a39e468c803d0333307475a407184ae04247598cb705be0b8416d8eab1d763a940cc8d950a221944749821500e23ab403189351a32041412d82251cf101c669185ef0bee01c4727425b81b2034c22784e3007212bc7cb86a319090666752825702123acc65b80fd01fe346473c8eb913361da45b481790d8a3a4c6ea82c70331092612b81091d66039c2a885111b2a04041248ea6800704247598eb70a46095c0068d9501fa040407f8ea70492346473c81091d66095c073822f00d2232446288090076000c03f425984ae04241248eb2801b04247598eb70a46095c0738097001a384c03581df11f6209c46288e50aa214447588f670bde1894040c59b1d6900360848eb31d6e148c12b80e701b2035c069800d1cf20414abe8d191d4e00f4040880f119e0926a958eb88123346401e81091d66148c12b948a801b025c0848eb31d6e148c12b80d70492165c12c88a5007601a4000800d1a32041c75380911d6214440b584fb055e0adc15986d51d264794752409180d234640488f8884b3095c0848eb301ce201446285510a3214447568eb11f123ad42718d19007a2fb2124ceb703aa025c0848eb30a46095c073825911f6354c46285ef0aa21444124425983c6095c08480691a32024432c89b484af04247598eb504ab136475c424f9baa092e11c8eb084933d9c7584247838e3fbc98c424397923a9211dc4df1d7108e60df8237a8e2393a087cde50ca20abc1598e93108e3a92084c109021e0a2a117c18d1d6908b61ec8ea4845702bc1598d971d4908a60148dd4844b33346ea413d9cf23464362818721a6375209bc13d14ba2bbc09b8b66825f275c23389cf0e9e04ba111c95d074108760e988fa843703c488741fb80a23e9a0f5c7850d423d020f2c09b229d072624481c904ee09f41328e9f1d724e7c78341c99a721a6469b41c58e1a13ea0aec73b0aa5022e196863b011502f608b85f70609022e3c5840f0fd20eac0458a0123c20a7c0e283bf03f605743e0831d12c2265c0e48223134a02f20e4c1610a8a19720e2c9610119022e1f3834907c61ec2036c40707ce0d24036808a800b1314002807e838305c44b290d083571dec7c5812b133d05ce94f94271991059e37d87db02ce41bc38d875104c21d4a0b3ccbf0a0e23d429f8fd682c70854008824e82b7425c15e4157828a4c3c691415380b63e9a0a4c5191ed60f12076c0ed1699051628f850d20a104ce2d69226825b0f5c3e34129906222c42d1852d1cfe341a091c04300fe38640788e7a82334a2c0a4895d156d023608c83ab011904661d583ad03ca072478240e19d5e14b475b40a98f4202a205ec53d0cb902a61a69360811b055c3df87e9053e3c2c2078b21140225c405e80e48117101c7864075843e0232018c8a521cd008e07092b10062008c03a86110c361ebc614407595f21ebc57e40318c32183c30e802325621ebc5864023a56201d408c80230d922c1c30d8c328047008c09194690116006c01881eb0151046604580230c3a183c30c801b161a1ca4234408b8046022c01787a3189e004400d837b04520dcc2208789066e4a3c66387611e8208ac11786630b26)) (q (ReplayFast.packedGroup 6 0x117447a8e4f0daa082448f81c31baa0484030803910da0884749922b1d49082600180d701a60abc15b82b31d263a9410b8063069e0a920fbc2571286201c409803d0006039c06b80d31bca194405682af056601c47498ea51c9e085c03182a503860d3c1a18af11ba9052606980d901ae2554753894d1b2a041468c80030ee61de412b81091d66039c65b85190292393c0fb8ff31bca070c15782b71baa3a4c090805f10da082c222867f24bd07de08281c19a3200dc00187770ee632dc0c9c179004e05f20a4c0d701b225346ca81091d66146406989551d4e041468c800304ae01c40678de481a317bc0e040cf9d6a03440be407180061ddc3b9877901ae32dc15782b3032500de0848eb30b2e00dc7568071019e346470c8805116220c445289791d5e16b4709814910ce3aac727938b1baa03142f785fd0383348c75840cf80e200dc75685970006095c0848eb301ce041c07e8105019e3a9c6ca8e791d5e025c28c85ad1d6a384c327806b03a2091c18d8dd51d76014c0e08815106a219c72791a523110706001877302123acc65b90ad232e06fc15782b31c9e3a94109919880e301c40828e79019e3abc2d6818d9d6a060c70940cf806e3ab407e8d950092042475985190b2e25e445988bf10260702038c597006e3ab40848eb31a3201c4757804305c501c62d6817c806f165c0848eb3006e033c06685210a3e3abc75885ad1d723ad4709807103ee34640be818c83ef3aac227825702123acc083810509c63a9c21d8e792672107c3a0888d1799063675c80030eee1dcc3bc825702123acc07380d901ae034c65b8d19031a39e44a689551b2a3a9c01e87410eb2495408d82af0566393c0c9cc8f1d49063668c816d100a20c448b886702262724727416d9a32095c835407182123acc01b85250f9a3aea01bceb5006e000c0b68d1900e206340be818b1cf20e347f58dd482db000c3b9877904ae04247598107020a3a9c73c864f02da16e422784e326721a5c3e683e51d7505b60828e7901fa36540838ea700ae165c00187730ef2095c0848eb301a632dc1c681270b5a4c74757808f032637540e38045239a3ac4228896b11d2088416082cf154901c601b80031a3201c40b68e13071a049c8cd81ad80c205be008815082db01c473c825702923e44405906a8293165c0a4800280e3165c001825701b2035c4a68d9512862014458883100e2384c0a4c8671056393a038c59700061ddc12b81091d6603641c681270b5a434475781f903ee037c9e283890f9a111475883d51d4206b201bc5970006095c0848eb301b2035c0698eab00e2365401b8e79020a255468c8ea705be3ad404281d903ba393c70985ad1d5e03444a188051162037c9e2844508ba3ac2068c17903164d146ea83492331021668c803d012e095c073907a806f3aac0f180371a32041c02b843b1d6a00dc68c81071d4e107c16f81d300e2365404b85970006095c0848eb301a6193c04281790312060c6ea8e130b5a434c757895d00de11140b74085812e0d8c4d489a102da251201bc1d300e2365404b85970006095c0848eb301ce01a401e8eb50c9e063401b8c1d100a202c41888fb10a20b941fc88691b46393c70983db235901c60848eb301fa040407f8d191d4e39e420f81d3010a3ad201bc64f031a424460e4003800600260388d948007002468c8eb50006042475980371d5a03440bc817d0316172c6ea91831d5d034601b8ead03e2034c06c80d701a239e44aa8ea70012346475a825702123acc4a18de5100a203c15782b7056622944678e931d4a424c8f28ebb0daa1b9c4c28eb0806f07c406980d901ae034473c89551d4e002468c8eb504ae042475980371286379440782af056e0acc4678e931d4a424c8f28ebb0dce052428f8eb0806f07c406980d90006035c0688e7912aa002468c8eb502123acc65b817902fa062c6ea8029023a16bc2d685a721ae21b401b8eae83e3042428d8eb281a3002468c803d1d6a000c12b81091d66193c60e818d100e202c407881310a2233c4348e4f01a23ab40f88511041107c612b81091d66039c66680ad0aa2375428f824a81a3002468c8eb5007a095c60e880f119e201c40981091d66193c0018519215a0514666824e806308e46ea40099d6a000c12b81091d66039c07e81051b2a39e432780091d5a146406881c7037e37547278239018a3ac42f7851f0062348a068c0fd1b2a042475980091d5a146475a81051cf2193c0838ea704ae039c856881b119e08a42ab400980123abc0838ea70006095c0848eb301b232dc22784e3267212b42d28eb9230e1d043aa8492801303f46ca8097020a39e40838ea71d6a000c0848eb301ce034c65b82591d5a015c00485111d6211442fc92c7286611742f78e4f037e073c068890f035e3754089811b07fe384c2d7819302e10346290806f0c9e2124422883f119e034442589d3061207c2004c1091d6614840828e7901fa365475a800304ae09ec46488c7204622fc4098ccd1baa0704004848f0b2e167470981930051070607e8d95020a39e46668dd501ce02b40e0825f837e17bc12dc0c51c9d09660828e7901fa36540848eb30a3209ec464902311564f249dd8e131be63752121c6170aa100de7538e93006e413c328422b9c9e082693c8eb08383039c66680ad131e093a0ccc1010515) (q (ReplayFast.packedGroup 6 0x21601b8e79002205e400082010c8a15448c488c91baa22ac09c847680e33ae40088d950a3201240778547006e39e40bc80011d4e0a143a080711c9e02142a988c7102602bc15782b3040207fc75287e902c6462424384391ba90216290851f0a463abc75880819f3a3ada038c7410a3203bc01b8e7902f2000403888790aae154c75886450a463adc248821e80e3231c40990ad0386011e0a68dd4806f00dc0c6403d8a3218aa01dcebb0ade3ac201bc0371baa062475a4037845e34640bc811d0022417a006c0110299002604b82a507a20abc75d80ab05da1fe2003c011029d000e40789348003034c0018773001a39e40008d9501fa34640038179030e04f46ea834100b20462003c0011b2a03f468c806902023a9c0038eb7001a39e40ea81091d66192c00485230006095c073803b1d4a00dc157906b02222014405880f1d562144467812d03e63f147278309174d00ee03481d50a462d34404906a806f00046ca80fd1a3201a40808ea7000e3adc0068e7903aa0424759864b0a46000c3bb87730ef2039c06b8cb704420a9464783d51c9e3aac04c841f285d00060038eb7001a39e40848eb30c96148c12b80e7012e07c42a888c7118a232c4098851006e09e40568001008e00f401d8e931a3209f47538307016100de01b8dd5001a39e400481bf04b500de0848eb3000e3adc0068e790c96148c12b80e7008a071c0478ead006e3cec05640378012042475980d90a220202006c0071d6e000c06c80d7129a042c6ca8ea7001a375401b8843010a0abc15980711d4a393c0ed8221054a070c08b90fa810b00dc40a80d701b225346ca81051a3200240848eb3232e31647568081a21a3ac201bc00d1baa035c06c894d1b2a041468c82571012250c013c18b1d69003600480071d6e031472781db0006003410b80d701b225346ca8097020a346401e810b1d4e042475980071d6e148c12b893505fa201c16f82e105b6204c7558ebb1d4a0df41ea82a50dce0abc62c8eb0801b035c06c894d1b2a025c0828d19007a042c75381091d66001c75b852304ae039c749893505fa0adc40382e105b6204c75d8ea518b202bc0e28eb08013001c00187790bde180c0848eb3000e3adc291800302562e7c0da8eab07b60d240f08ea50012365407e810101fe34647538e791386192c20f8851076e05e409e400980062e7c755812b036a0f6c75280071d6e07840848eb30a46039c0048ea70216041c73c8d1900d205a4aa840098006002409581b507b63a9404d8b9f1d560b940038eb703c2042475980e7001a34640828e790c9600dc20f81c703e637540bc805306a100360848eb3000e3adc2918257007a5622004c1091d66001c75b8185004e39e408280091b2a001c75b8081019600340488eaf01da3ac2040c1091d66095c0038eb70a4600246ca80271cf2041468c810b1d4e022400186250b2e020470983751d560b7c042408984ba238a013c1091d66001c75b85230006039c32581d501123aac0138e1301021894472885303de060c75a4081800e020475b408f8a323cec8564089800e3adc0848eb3006e09e420f8ea7020e34649df8eb4806f001c75b81d502123acc32585231096237c314400982123acc0038eb70a46000c07380fd020203fc68c8ea71cf201a43258009004e3aac21d841f05be09e442580890cb226aa013c12703aa0dd41c6859721a218940bc88e510a607ba004c1091d66001c75b80ff1cf2192c07e80e71c261b142eb884f101205b2003c00304ae042475980e7006e052473c820b000e3ab40138d190382048c0218805100e202c41f881310a203447278009215a4e640f78d950c8a04049548ea70bde107c0d78eab023607da004c08f001103460038ead04ae04240a48027038234640918805114a000c759812b036e2724068408f800e3ab412b81090292009c0e08d19024620144528e7900063acc0df80311c9e3ac409581b70bde348a013c1491cf2000c07e8d95004e06fc0e38e4f1baa04ac8d28abe804f001c75681091d6603f46ca8519020e3a9c12b90ad1036233c4c88ebb0f9a042475980fd1b2a001c75690ad102e21440838ea7000600dc0a48e7904161ddc3b9825701ce32dc755843b0242107c0478ae303da009c0c78e1302b22b02003c0071d6904867538e791d5610ec56e40078326346407e8d95020e3a9c0018037029239e4105825702123acc073864f024206fc0188e4f1d6201c4a5e851f02d60f0c1ed8001000e254475241218332064c68c80fd1b2a000c01b81491cf2082c0848eb3223e214c46782090242113c2288eaf1d62144413d420982123acc0cc81491cf2000c01b820b223e2134409864f0326346407e8d95020e3a9c073914d015a082428884511d61082e0e981d11d5607de1ba8e12824303f46ca80030ee61de40698cb7008e01147498dd5024223a20ccc1491cf200dc00187770ee632dc0bc8183004e384a0c9c1491cf2042475980790382064c70981d11d6a193c0b6880b101e214446790d903ee3ac401881991b2900c60e3803083ef0424759851f0491064e03c8149006e000c09381710352000c01b812702ee0d04a614149806e000c3bb8773196e041468c819302923ab406980d901ae2554753894d1b2a041468c80030ee61de412b81091d6632dc4a18805207207dc2888eb108a2) (ReplayFast.packedGroup 6 0x2c46ca402d805a06b2044c0031d6a136c4a1880f119e202c4288807102603a495886450aa2148c292851f1d6e3aec75889c9014a043c7278ea710d2022473c402d8002026c08e8e13023e393c0eb809900d600b42278eb50006000465b80dd096e138c2708d191d6603a44a1880510622e944338eb70b2e150488180e51d760b648a440dd823a384c08f8e4f03ae044c75a92b10c8a000c046815f106a3e44427880b10d239e47ca8d190476250a06cd2b10c8a000c0548e1920e64142057c0e90006250c057880b1d6e214466f40d79d4a0ebc753404980923aca069cebb05c23a9a068ce4f2562191400184d51fe605944a18eb31d62202c299885110d239e43298feb0f2a1e84a2d8b431ece16ca067c94301d24572065c0111cd502d616c80e48107346400180828163000486740af81f2000c4a188071016204c4288ceb10d208aa054c0010a32026e8678d94812319246818c1c811b165c2cd84ad0a823ada02ac0031c32203c467880b1152179c0a2859700a900a62ce80291c2501d63278e7880e301c454c8a9a80e31afc10140559f123ac201bc7390daa2584757800101ca0c0c16c8ebb04ca14bca4e4027a93e17a2004c4c90011003e264859d001342a44a14003806e39e40138d191d6a062c6ea8003000205e40ff800f0299000e01b8e79004e34640be8eb5031637547f5811d00063acc00080550ab201d400480a1082606d2004c0711d4e00dc73c80271a3205f40018eb300aa1564000807512a63a9416d86531d6e191475a818b1baa1e542cb8feb00123654074806902f232dc7278b4303ce3ac419e83ce80eb000c75980371cf201543298eb70c8a01c475380271a3205f475a818b1baa1e542cb8feb023a00246ca80e900d205e4755875d23824c7c16f807480ab00040bc80371cf2000c75980271a3205f475a818b1baa02343ca8feb0f42015401b8e79004e346475a818b1baa00040bc817d040e103c7f54071806e39e40018eb302f20004038808d8abe0802038c0371cf2000c7598179000201c42ac895722fa000c75980371cf2194c75b8645004e34640be8eb5031637543ca85971fd604740048d9501d201a40bc8eab0eba470498f82e500eb033c3018f671c9e079c7584071806e39e40138d1902fa3ad40c58dd50f2a3fac3d080031d6605e465e8055a3820c2c1564047811a05d2013c0031d6600dc73c80270ca63adc75a817910463ab402384b709ca157c3be8eb91d5e111c48c88b310aa00440bc814d1baa094423a86c91451011e0138eb500063acc0bc8001270a02546ea8021002205fc09b8e130bca05c43c98a28804f05e4013800d1ba900ce17d8ea4804f00dc73c8eb502fe3ddc7094009806e39e486480088007000c8648003006e39e4004c027016a3752001c0091c26011c0018ead1b2a00dc73c817900023ad40be817f1a3237547ca8eb9096e138c019917d1d5500ce757859d12c2022403580ef012e07740198eb712de3aec132948d204630ea019ceaf01de025c32380330ade3ac4288948e80673aec132873b034100260048179006e39e40b8802d02ea000404681fe8013000c75681790002015486890d3004237540048eb50316346427180948013365401b8e7902f201548698dd5008a4d1472781c3008e434401680890042165c077854700023abc03780091d62473425b80950219002601b8e7902f2434c6ea8045268a393c0e190d1022600d40108033000201c475581d920ae3a941778009112607fa038d0d1005a0bcc4a78cbd0f321f7403a4055808e365402a8070811f0bd429f874e804f009c68c40719baa02a41b680371cf205e40008cb703fe1074216806d1d561d740da834b1c9e070c82c8ea505de48dc9a486f90a9501560018ead0152011c01b8e7902f200044b0805508a6115444e92cc80ab01848be8222808f05e40088eb500aa384c0bf804680ab000c756828b000205e46558ea71d721d0401b8e79002201c46ea805502f2080406e825080ab00dc73c80031d5a0a2c00081791956138c75785211d4e3ae43a0828500ae01546ca80ef040207fc322841d2a56233443f941f062e3a941578162810b03bc74380ac80e3015c08e814e80ab05e400084b71955012668c801f89b63ad2001c0030033133c75c40039b2a1464024801900aa000c03880a51d6211242388011005a007c0bc897f029e04ec6ea40719a32146402480371cf202240d89157100e204c30b90ac8007006468c8d95115e000a02ac0191a323a9c6ca825d0a32205446088c9121619444c882af05663a4c75d8ea5042a211c17d82a71d621b54a9840199b2a14640248071003e01540298e931baa3ae434080851d4e1944658881500324eb2042c519009200dc73c8089010a22ac23b85911d69021628c80ef006e39e40bc88c90aa21914a3040719b2a146402480ef1d7201c413e8e930d02021475d873b02ba232445588f708ee1b4c2ee8eb4810b00dc73c8eb912c205e4000809500e202246ca827d1d26021434080110a3201242a38cb712de023c42b88ab1a2e4f3c23b84450032111c7588233046a3abc15a813b1a36375488188b8811f146407788151192090c85640898a4a148c75d896f1d6d02164b08001010a147429283190d0e265c14a8eba810b00dc73c8eb90d02146402480ef02f202140478645201d)))) (q (q (ReplayFast.packedGroup 6 0x50cc47a8e4f0bde021c68c80c50009021e228808702ce1c5a023ceb31d5e148475a84c10e72000c75b8647297e155468c88c50252384c942804681db3acc39c8eb51d5e14840048dd5008a130404285111d6203bc07640d18a4200246ea8045098202142888eb101de000c32789d3119621440f7886903aa0342076ceb31d6a3abc26085210b2e114439c80031d7203b475b86470aaa232446b80c30bd503b629e803711e9039e28d80ce81bb00048e740d7801237540e3864b015d0346727845d1d6d012602480d11d6a346405482551d65012625b80d7096e114429d8f972432000465b9297188a19cc0d580491d66526c96a847c8093151c25b955f0091036604b80091baa000c000811503be22d416c89ce81af381c7c440d1896e3e240008eb509b63acc7ab85fd1686294a065c5ad1f1103160048dd50386045c4028807107e204c0d780091baa070c00081db03b23adc755853d12a6253c06b4047832a011c49940c18012375498c88331026145466640b180122da46ea4091801237540de811700063ad40488ccf1a3202a4756407b8002269429980091baa210c7d8807b1d4e255c17983c680f700246ea8117039e210c0d785ef000226940588ebb00f63d9c757407b839e0264037852f00f502c600182f506023a9c0448eaa815311440a34091801237540e785c91d66024407893bf05323adc75693c31eae3abc2f784c90b4102460e780091baa045c70980911a3203c4174829910863ab40d7809b8bde3d5a048c1e30012068c7098dd5022e000c4118ead199e20a4418944910ce3abc2cb9552811303dc857408392324b7c66740619686180c25a87710d65017e000853912a5016672781170bee06ba021c057005b138c23f402992c200042aa952b0e763a9c0608eba801b38648398144801300040148ead00123abc0068e13023a00b475980a91be6346404480d91b2a148c28f809f00b22454a638eb71d623dd40a585ad08ae08f4767402d805a003470980291d5a3ad46f98d1909aa017a016c0091d5e14d40068e13023a32dc01680e7095a3e5c2d48df312c20182016c80710aa002475780291d5a4ac400084b709ca157c68c90cf1d721df40218d95005a111422b849d1d62144c6298472805b0024757896109ca0034709811d196e00b43bc877300c321b4144402d80123abc2728d1900024ac48678d9501d22584034880b10a220244028535001a384c3228003005a39e44348e4f249646b442f82d901063adc03081b30bfe3ac2041c5ad026645a43cf87b680c3003470992b110be0b648d6924b000200247578961005a39e42728d19219e3654074809700d23adc32d860103aa1eec2059027054614c41ee87c51d7500b629a87950e9e3fac0c886530caa2a0c2d8840d073500360148ead1d6a4ac43228003000200b408f8e4f00c2003468c804301223acc0418805101620c44288ba51d6e194c8678e7910d23652048c00d1a3200b408f8e4f00123abc0148ead000632dc06c8e190a4a201475d88312206165c433400d805a003404980091d5e000401a80dd013501860148ead00a73ad4019c4d31d7100b60148ead1d6a00b426a8060805b00cc7278053005a01860688d18805b39e40148ead1d6a4ac43228003000200b4018405380523ab4958800100c23adc3298eb30152001c68c80890135001e029819b000d01860198e4f1d6a000c5d28f911016017c68c819b0019017e00180b0806701ac0148ead1d6a032c75b859b03be02448cc8061033634640198eb30a460362019d199018a01840cd8d1925620f0c2f780091d5e19140018001196e14d44e782d9006605441f48fa71eca365404b894301d220146da8d531d6214c422b896d1d7500ce16c92b10c8a000c02c805f1b2a3a4c04b894301d220146a990390a6236e40198eba8123032c75b8eb50b3605540148ead000639e40688d19034e010c048814b00be008a065c155139246640628eb10bde018406581a701a3014c0b740cb80523ab495886450ca6066c75981571a3101860a6814b00be3e3a018c043183900b6405885110d2026a004ceb500523ab425d80030002433c6ca802d1d62144c0188e131be634640b28943001220142cb88a50f2a263c12f8e78806300b475885270002433c6ca80291d5a144c75a84bb000616748a084c3116e17bc7c8886704b500b600090cf1b2a00b475984891d6a4ac432280030062384c2ce806101c2194c73c8237152e21a2018c02d1d663ad40148ead09764ac40018df31a32250c40288b112323adc32993bd1cf200c406840619d6a00a475684bb25621914001859d228222dc7c888a910ce17ac7278023023e032a016ceb500523ab425d92b10c8a148405480ef01b2154468c88c91be6408c9e48e1280533ad49588645000600040168eaf00de03f475991d11b2a025c0308eb10a4e04040768d19128603a400488051016165c2cc802910a23adc29b86531cf23b3c4348e4f01424664072841305b208747554101805a3abc75a80ff898e3ae2030c0fd1d6600b47578eb501fe346426480fd1d6603fc68c8451284e02948e88d95005a3abc0308eb50006250c4028831090a3b7c080811d023e384c727859d10cd040611f815081ff1144273937881fb00b4073854701da13bc9bc40ed81ce0034049937881cf004457840b19286) (q (ReplayFast.packedGroup 6 0x166c06c404380863ab4054803c80873abc75a805500c2384c25d80431d71018675a80091baa000c0008195012a015ca5d8eac80ab3abc75a80091baa000c25b803d01523ab475c85910086384c0ca80551d6e166448c88b3116e3f8445489390bd2393c009934480ab06541c58f7b01862a02021ceaf088e00246ea859100de011404b8003000204542ce80431d6e01549198ed1019a09946898143223a0074419883b06763a9442a88db041a11d427e85e880ab164402288b3116e21544549490808724bc7c98918807b00246ea81cd000900ee9de8f85241a3dda01bc4f3005e00246ea8eb50006000465b80eb03aa071c324800503de02a44278ead20462464757802d89ca00b2017cd1901d2007a016c4570a763e5c90c8f89252e3d9c2b58569188a19cc1208b430c5e1dec1ed85b48053000465b802909ca3464079918d1d4d00a622b853b1f12040c2b487e524c6482c1f580da803f3ad475880091baa346401f8003003e3acc26d864700fe201440588b1115200b40148ead0b22246475784f100a900b63238eb100123754001853b1d5e16642c740299d6a007c75986471a32136c29180030012375401f807f101e233c2a88805106224bc709880b115252fc39c80a500d2000407282d9174e393c092802908fa4b44042899f1d5e00bc2cc85ea8053346475a8eb309b600246ea8003007e01fc40788cf0c8e148c27780291d71007e75a80091baa346401f8003000214cc00f85690ada12dc03f8805116220c445e892f1c2600b4a1388771d5e3ae42cc8036805b14cc000856d1d6a3ab448c8eaf252e1b5439c80a500021d3c16c871f1d7614c4389401f8c8a14cc3108eb5014a00246ea8d19007e000c000807d100a202c458883111be22a44978e13003e3ab426a85911232179c2f68eaf0b2e4a5c7b38457282a3ae43398013244e1cac030401f8c8a14cc75a8d1908a2509c00f855f24c652d4336847c803f3d5c2f78621014a00246ea803f00060004a4d8eb909c23abc0708599064a189475d81e121b63aaa00cc0091baa00fc00185330a6a3ac475784c90b3242a403f40179d72006468c8017051100661578005014e139c00c82b5050a4b44168929c803300643be80571d720abc13e8ea705663a940b1868b016e3aec39e80c3167100664b08005000214e400f827d00323a9a00fc539014e000415a89570509005e00a84df1d69005600280091baa011403180151a32139c13e8ea7002e3aec170873d1072124c15782b30f923a94659816280330acc75282fb01c9005e00280151a3209f42738961002e091400285391d4e000407282fb1d4a0acc552401789ce11f200ac961000a00246ea8045000601e44a1891f100a201c157889511623f8481f8ea7002a393c08b813f06aa086481d81610d16000400c82bf05de269437540159d4e018c4b08015002e3aec00c881d1d5e084422294c880333aec34493b9284e3ac400c8eaf09c2113c29a8a671eb900662268210802f000429c82f5139d005675382af00c6089c0048dd500060a3c0b18d89057e085491182ef0d161a241e18eab127e3adc00a813f057221cc19992bb20b6058475d4015822625ac0b086ea800b005c14580171a323acc00f8017007a0abc68c8019002a018c0048dd5005a045c72780a1022a384c0058113000a3acc07780450006000406789430a222024758845112d6117410a8eb71d4a148c06b8e79011e0e5c75d8eab03c2079200bc0150012375401681151c26045c7278113000a3acc75c800304fa3a9c3a080170926136475a40178126506486887b300262a7a00ac0091baa00b408a8e13022e393c05081130032001475980a700023a4c1448015055e0ad415b8ea705de0cd420e801701265064868806d01160aa200bceb900123754001874b032a3ad473c84d90c9e124c0fa873b0a2200ea00aceb905123a4c0048dd5005a045c72781151c26005400b8019000a3acc0778045000602ac40a902310ae235c1188233026a010c3a58eb509b2124c364819500ea17b2021c4b709c6024c75794190b2e037a01ecd190006334a016c0191d6600246ea804500063ad4016803d0086039c68c40858926485c23e8f890a9a018c2cb802f0bd5010e00c802d00ae010c271921680873acc28d8eb31d5e148400c8eb5005a00f407780091baa01140018001015a021440a881b204620b446781410aa2191c2df8eb7092a087c75c874104ca0bd4753403d89820124757402d9d6a3acc07780091baa01140018eb10a2202b440a882d0282095400c8003001237540228eb31d6a3ac4288803d1a32015c07780ad1036233c28f85510b7e4734757844f005900f626d80ce80333acc75680191d663ab400180091baa3ad48568815105a03bc2c88ccf002e00f2002ceb301de00246ea804500063ad40028ead099a1644856803d102a005c09840059d6a1ce475980091baa01140028eb10a22147c12a8084800b00142278eb50e723acc0048dd5008a000c0438eb70c8e148ca5f80431a31021e00280491d6a3acc0048001010e39e432780af1a32015c27180950196068a043c0050092113c000821f008e346427187232431011e052800312863d9c22e85ef018a393a002ceb50e723acc07780091baa011405380031d5e130429080850a223ac4052845101a239e4076804708ba) (ReplayFast.packedGroup 6 0x48ac9568e928027078c75b801f1d62002c2938eaf0a3e3acc0138eb50012375427280151d5a164401485ad225e44847bc80351d7230140098176805300246ea8eb50b22078c00f8eb10006384c0d18115239600c46ca40279d6a002425b823b1a3200540198eac802b009c411400b9d6a3adc0f1800b0476346400a8eb3000a00a46ca40159d6a002c11d8d19096e3adc0f18009002a012475640159d6a00cc005c02f1d76005475581d31d6a3adc00f8eb1013a00246ea80010016346401f80f1006e011a005c02f1d7600547558eb7000201140058043006f0074172400b9d6a3adc0f1801f1d6200246ea806b001601bc7098eaf00a63acc0028d9500763ab42c8850d006d014e0378eaf00d6384c75a80091baa4f0c2728ead0b2226ba022c0f901d63acc0fd8d9480873adc0178ebb0a8a005475581d3003e3ac404e8001103e209447d881310fe212c0218d95013e014480382af01ca0bd480b8ea68087074c0048dd50006071c0028fb7011207b41578ea7083a0192017c0151d56074c75a8eb703c6007c758809d00123754001870305da00bc75680431b2a011407581c7000a014c0238d191046068c9e18eaf00de113461a91d50392212c0448ea6808f01a40234053801237540218d95038e03ac0178ead002a3aac17681d31d6a3adc00f8eb1013a12dc0298d1900d213248138eaf05d244947094053896e010c6ca8005001200bc7568eb51d6e078c024c00100ae02540d193c301fe3aba023d0011839010e01780dd1d5900f68e88eb28077138c8928196805f005475582ed03a63ad400f8eb1013a00246ea8591004a3464017806b001601bc7098eaf00a600dc2868eb309ca26ba01bc01f1d6211240048dd5009a000c23888a7115a229441784f9028217bc0de924b1c9d00c62898cb8805f3ad4019801f1d62027475a80151d56074c17680251a3200246ea859108c600bc07c80eb01ee3acc6ca8ea700a20b3475c8031114e22c425e8eaf09ca09f47498695297100c600f8eb1089200246ea84750d0202cc749402f803e3ac404e81d305da009468c8449001237542c8804d204e22ac238802d8a2643246ca402580d2135407890010061005675a8eb703c6007c75880091baa0004012853712a63a9400a8ead009a1644224802d1a3206a403484d501e200c440288071012229442a84710a26365404f89471d7607947cc81cf03a217bc7278e130376049420990d0805b00246ea8eb5002a3ab42c88eb7003e3ac40018001005a3aec71d89471b2a02842898cb9022e393a016c0091baa0054756804d1d6e0004012853712a63a940f1801f1d620b9c01689410142027c7278d831b2a24dc289885a805b3a9c75282e7003e3ac436b87030012375475a8ead0b223ae4269873d005a3abc27284931c363002016c4bd0d3230f200aceb70002009429b89531d4a3ad40f1801f1d62002400a8d191046068c9e18eaf089a3ae44b084c7128e250475d89131d52099475392290e7a30f200aceb5047603c40048dd5007e3adc00080250a6e254c75a8c1d100e204c8e88d95038e02ac15a80151d71009675a8eb7003e3ac40048dd50006000475980050c9e365404f89471d76009468c803f001a136c60e94bf1d5a201439f805d20723a9c8038d9b01660abc7528e93041a20f2012ceb51d66000475b80051b2a027c4a38ebb03c600a407c864f004a3abc00f8eb1089a3ae439d9229204623244e940258002027c4a38ebb003e3ac42a0802501ca254c16c82f31d4a3a9c07d873f119a060446e8ead0e22113c271913a80533ad400484b7099a13048e58ead1d5e009e89281a2804b007c0008e3b12a6244a011cd9b1d4900160048dd5038e0012010cd070b4620ec45d9140803f00b46ca801f00a200ea00fc0211d6e00b46ca8eb509e6346400f803701e63acc753802901663abc26485990012375400191d100463ab42c88027123100860168d95000202e40048dd5005e3ab402680211c9e045c04c802d1b2a3ad40018001055e00f4012805100b623d468c8e930daa01a426a821f05b20a74752820d052e21ac40487f11c3201fc2238eb300523aba01ec02d1b2a00ee0008ffa805f00b406e8d94804300b46ca8001005e3adc4e480211ff500be0168d9509e600bc75990c9006f346407a801e805f00b46ca84f3000232dc299802f1d6e43247fd8ec11a32007c01280f301e2141c7538e790df210d41658f65040900be05285fd08ba142401a80250cf23f3c80380c723d100b675a80091baa01140168e7901d6071c01b80051d6e14cc0178e4f0bfa3d5c7568591277a384c0bd864510e21e6455d402f805a39e40048dd5038e001475a8117039e00bc41685ab01223ab44268f571082019a017c84f00f500b675a80a500123754001802d1a3203a401d8eaf0992250c0178e4f03860a64062800501363ab2017c02d1a32000c75a803b1d5e13244a1880b1152201c42a8805116213cc0178eb7001237542fe803d1eae3df475685970b22111c9198ed10bd211d429786bf03d500ee279802d005e3adc000821f0a7a346475a80a50012115c01d8e4f0bfa54047a281b703724ef4010812b054606941c7812e8077115c07480091baa070c14c804700923ab2016c001196e010c01680430a763ad40048dd51d6600140e18e4f0076384c04080ef0a46))) (q (ReplayFast.packedGroup 6 0xc0058011001200047068725060225c4582894f020a1232001c0110012204431981cb0ee21804a0382d50836038c001400b8022002400088110c661f7473987d50ee21c94300940700070b5402540018006002470686330fba002c9468e730faa458c3b887030c02501c27994150a7e489c00680c7049a006c13580bb284e003c009804f26f6313c03880010d3a379c714817f1df1004e2a3801b04d651d400d8acd175e2eb4488400fa84e4a348b1941500220f040cf804e801b18cc3ee9370801718cc3ee8d8f1c1a18cc3ee800b00120034071841703fe42240e58771280e18cc300941500061f740da800f26f6195a007c0351ca20352006c1cb0ee238343ee800e801726dc32b4005821618cc3ee8e730faa1dc417a86010a7e0012001c63302b6002470686330fba000c0e587d50ee2501c91293b9001607e4006800f8c620392006c0e3082e012a005c00913f1000e31987dd0a7e000c6c780059c1a18cc4e7899d0656501a001c53f000618cc3988301000a3af43ee85070cae00d43b89407000a383431987dd1136002c78781b4801700d459940099c1a18cc3ee8077001201cc4c081fd1006039473987d50e621dc4025940680131f743198077254a200a002c009000a2842004c6fb0c720c5417c40058df61f94002865312c21b7a002c0050df64a142af8009001600344e589b6801b1bec942800b0aba1f943a98961129d002e3138fd712c225c2004c1730ba9001600287e506b21bec107400586b21bec00480050056157c0b3871d129e47dc1988946800b0024336800480130d645448f52800b1bec72e40038c66072c1808e72800300246ea8e13022a007c7588eaf0a4e001473c80030002002c759800d1d5a144c6ca809f2192377c0108eb70a6e194c4a4856d02a64112006ce1300163acc75780051cf200040068d95001e346427380151d6e077c00940158ca6294a009ceb50b3a00246ea801f1d62000c689883b117603fc9e2400f803e3ac4001800f1d69003601e800b803e3ac40028e790a2214346ca887d1d5900160008013000a365400591cf1d59002e00980051b2a002c759864b003e3ac4001800d21923462009ceb500263ab400f8eb10012375400580191c9e007404e852903aa00540128d190052005c2f7924a803b007c758809d00263ab4005852903aa00540128d19001237542c88449000612dc27284011d5d005e00f8eb1013a004c756800b0a52075400a8eb5004a34640048dd50b221924001802311aa007425b80170bcd007675a80091baa007c758800b00263ab400c8e4f013a14a40ea8015004a34642248029004e0ac447088bf0039009e310801f196e165c2cc92271d5e14d489084b308b2387c30081e88047007c758809d00263ab4005852903aa00540128d190892229400ec02d09f1006608b81bd0bee16ac65d890e802f139400c4015802a0b640058017003308947574017800214d44b080e4802b02fc00980151a32005c68c8ead03c600246ea80031d6a06a42c884d514b9005e0048dd500263ab4026800b000612dc03f880b11523ad43248b4e802b007c75880131d5a112400580091baa000c00a84b709ca3abc6128eb4802b005470980171d4e0b640098ead0016188400f80091baa006408b8e4f014200c448d81bb1d5e46bc5f584bb1d69006600a8e13002e3a9c13e8e93019202fc0098ead0016075400f8eb100123754001800100323a9417282e7041a3aac75d827521b6094c42880a1013e191464881ee8033005470980171d4e0b640098ead001600246ea80030146246c757801901063ad200cc0091baa071c1618d94802f000416f82db05c23aac7528ebb0146436a00ac0c9003e3ac40098ead089200246ea804d0016075404e8003022a4c6488e80151a3203046ca8019002e3a9a00cc05104fa3a4c1068022802f0b7c16d82e11d563a9402f8eba802b3e4440580b08027006470980091baa002c00e9319106a213c00a8003002602fc2eb8645002e12dc00f8eb1000203046ca91910ace15a4193853901a5004e00580191c2600740048dd5022a007c758852903aa02740018013116900762cb85a30039006600a80271a3200bc72780a100323ad2018c0a100020b6407285391d760bb4173822d1d5500660788069003e3ac4005852903aa027400180010c92006405a821a805f34640048dd5003e3ac4265800a804f005400f8eb1001614a40048dd51d6a1924013802f017a393a017c057002e12dc0508125005e3abc22792d1007100be75a80ff002d009e2cb8599003b50b475740179d6a005400581d50006192400b81ef002703ac0094017802a002c0ea801f1d6200246ea884d108201644268813002e00246ea800b03aa0054324801d1a32139c8c8805710c2078c41181a3024a027c00f8eb9050a058418c82cd1b3614d413f89132086099460f40178012375400581d5002a192400e8d191b2a3edc273801715e5007601f8c1d206a436200ac0091baa071c009d1d11b29002e0f1801f1d6200246ea8eb71d6a002c293851f1d5e3acc01380131a3200fc60e88051062005475684e1224a113c709808d263100560f18eb7003e3ac400585271d5e147c759852b1d76009c75a80091baa004c68c803f183a201c42a8805207200042c8844908e2144c27a8d95013e00740b08ea51d4e) (q (ReplayFast.packedGroup 1 0x1a34039800100820004008863328aa001c3ee82bd0ee21804a03814d0cae363c0ce897b082e1f54002824d1cd60a0a000c7af1c1a18cc3c780010016) (ReplayFast.packedGroup 0 0x12b10bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37451 : (runProg 6 (evenMask 217) (s37451,get4 s37451 0) p37451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h78 h79 h84 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3337,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z806 u78 78) u79 79),Z4626,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R Z1577 u63 63),(R Z5668 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7177,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨(R Z164 u20 20),Z3551,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4866 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1761 u102 102),(R Z5783 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2576,(R (R Z7449 u28 28) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z363 71),Z3805,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R (R Z5006 u78 78) u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1911,Z6766,Z1911,Z1911⟩,⟨(R Z2821 u102 102),(R (R Z7761 u28 28) u116 116),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z551,(R Z4274 u106 106),Z551,Z551⟩,⟨Z1372,Z5415,Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z6916,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3385,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4741 u78 78) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5699,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z7243,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3616,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1062,(R Z4921 u78 78),Z1062,Z1062⟩,⟨Z1797,Z5840,Z1797,Z1797⟩,⟨Z2635,(R Z7548 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z421 65),Z3858,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,(R Z5030 u78 78),Z1217,Z1217⟩,⟨(R u7 Z1984 7),(R Z6825 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2856 127),(R Z7823 u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4421,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1392,Z5473,Z1392,Z1392⟩,⟨Z2206,Z6981,Z2206,Z2206⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3443,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4796,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1657,(R Z5727 u102 102),Z1657,Z1657⟩,⟨(R u127 Z2444 127),(R Z7287 u108 108),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3665,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1104,(R Z4953 u78 78),Z1104,Z1104⟩,⟨Z1823,(R (R Z6694 u108 108) u116 116),Z1823,Z1823⟩,⟨Z2669,(R Z7616 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z462,Z3990,Z462,Z462⟩,⟨(R u121 Z1265 121),(R Z5224 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2021 71),(R Z6861 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2897⟩,⟨⟨(R u46 Z656 46),(R (R Z4513 u102 102) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1443,Z5556,Z1443,Z1443⟩,⟨Z2244,Z7054,Z2244,Z2244⟩,(R u126 Z3208 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3503,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z4842,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1706,(R Z5756 u106 106),Z1706,Z1706⟩,⟨Z2507,Z7342,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z329 71),Z3752,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1139 7),(R (R Z4981 u78 78) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1845,Z6741,Z1845,Z1845⟩,⟨Z2748,(R Z7723 u108 108),Z2748,Z2748⟩⟩,⟨⟨Z517,(R (R Z4080 u78 78) u102 102),Z517,Z517⟩,⟨Z1331,(R Z5275 u106 106),Z1331,Z1331⟩,⟨Z2074,Z6889,Z2074,Z2074⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z725 7),(R Z4566 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u125 125),Z5617,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2260,Z7123,Z2260,Z2260⟩,(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z4668,Z811,Z811⟩,⟨Z1581,Z5673,Z1581,Z1581⟩,⟨(R Z2347 u125 125),(R Z7198 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z182,Z3570,Z182,Z182⟩,⟨(R (R u84 Z1020 84) u116 116),Z4871,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1765,Z5790,Z1765,Z1765⟩,⟨Z2596,(R Z7464 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z367 71),Z3822,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1191,(R (R Z5010 u78 78) u102 102),Z1191,Z1191⟩,⟨(R Z1921 u102 102),Z6774,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2831,(R Z7772 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z559,(R Z4326 u102 102),Z559,Z559⟩,⟨Z1377,(R (R Z5454 u102 102) u106 106),Z1377,Z1377⟩,⟨(R Z2131 u106 106),Z6926,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u57 Z3022 57)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z869,(R Z4749 u78 78),Z869,Z869⟩,⟨Z1637,(R (R Z5709 u102 102) u106 106),Z1637,Z1637⟩,⟨(R Z2425 u63 63),(R Z7250 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z267,Z3633,Z267,Z267⟩,⟨Z1073,(R (R Z4927 u78 78) u106 106),Z1073,Z1073⟩,⟨Z1805,Z5860,Z1805,Z1805⟩,⟨Z2656,Z7587,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z428 65),Z3862,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z5039 u78 78),Z1222,Z1222⟩,⟨(R u7 Z1992 7),(R Z6837 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z2862 127),(R Z7829 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z598 u108 108),Z4441,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1423,Z5482,Z1423,Z1423⟩,⟨Z2230,(R Z6992 u28 28),Z2230,Z2230⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3449,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4810,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),(R Z5733 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z7305 u116 116),Z2461,Z2461⟩⟩,⟨⟨(R u7 Z312 7),Z3691,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1114,(R Z4959 u78 78),Z1114,Z1114⟩,⟨Z1827,Z6716,Z1827,Z1827⟩,⟨Z2677,(R Z7639 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R Z487 u78 78),(R Z4006 u102 102),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1274 121),(R Z5248 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2036,(R Z6867 u116 116),Z2036,Z2036⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u46 Z665 46),(R Z4518 u102 102),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5589,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,(R Z7058 u28 28),Z2248,Z2248⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3519,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R (R Z4849 u102 102) u106 106),Z958,Z958⟩,⟨Z1724,(R Z5761 u106 106),Z1724,Z1724⟩,⟨(R u57 Z2524 57),Z7352,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3757,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z4987 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1866 u108 108),Z6749,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2764,(R (R Z7737 u28 28) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z523,(R (R Z4084 u78 78) u106 106),Z523,Z523⟩,⟨Z1339,Z5360,Z1339,Z1339⟩,⟨(R Z2078 u102 102),Z6893,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2951 121)⟩,⟨⟨Z773,(R Z4582 u106 106),Z773,Z773⟩,⟨(R u126 Z1533 126),(R (R Z5653 u102 102) u106 106),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2266,(R (R Z7133 u28 28) u108 108),Z2266,Z2266⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3372,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),Z4686,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1588 127),Z5682,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7210,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u84 Z186 84),Z3591,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1032,Z4877,Z1032,Z1032⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,⟨(R Z2610 u116 116),(R (R Z7484 u108 108) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z386,Z3827,Z386,Z386⟩,⟨(R Z1203 u20 20),(R (R Z5015 u78 78) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,⟨Z2848,Z7798,Z2848,Z2848⟩⟩,⟨⟨Z573,Z4340,Z573,Z573⟩,⟨Z1384,(R Z5464 u106 106),Z1384,Z1384⟩,⟨Z2151,(R Z6955 u108 108),Z2151,Z2151⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z4775,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1643,(R (R Z5713 u102 102) u106 106),Z1643,Z1643⟩,⟨Z2429,Z7258,Z2429,Z2429⟩⟩,⟨⟨Z271,Z3642,Z271,Z271⟩,⟨Z1077,(R Z4940 u78 78),Z1077,Z1077⟩,⟨Z1815,Z6002,Z1815,Z1815⟩,⟨(R Z2660 u116 116),(R Z7591 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨(R u84 Z1227 84),(R Z5044 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1997 7),(R Z6841 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2866 127),(R (R Z7838 u108 108) u116 116),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z625,(R Z4474 u106 106),Z625,Z625⟩,⟨Z1430,Z5513,Z1430,Z1430⟩,⟨Z2235,Z7038,Z2235,Z2235⟩,(R Z3120 u108 108)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z4828 u106 106),Z917,Z917⟩,⟨(R u65 Z1692 65),(R Z5740 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z7326,Z2488,Z2488⟩⟩,⟨⟨(R u7 Z317 7),Z3703,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,(R Z4966 u78 78),Z1124,Z1124⟩,⟨Z1831,(R Z6727 u108 108),Z1831,Z1831⟩,⟨(R Z2689 u20 20),(R Z7669 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4022,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1280 121),(R (R Z5258 u102 102) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,(R (R Z6879 u108 108) u116 116),Z2052,Z2052⟩,(R Z2925 u116 116)⟩,⟨⟨(R u7 Z710 7),(R Z4534 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1476,(R Z5600 u102 102),Z1476,Z1476⟩,⟨Z2252,(R Z7078 u108 108),Z2252,Z2252⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3527,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z4856 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1734,(R Z5770 u106 106),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z7390 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3783,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),(R Z4994 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6756,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2770 u125 125),(R Z7743 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z541 u79 79),Z4206,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1358,(R Z5373 u106 106),Z1358,Z1358⟩,⟨(R Z2082 u102 102),(R Z6897 u108 108),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2956 121)⟩,⟨⟨Z782,Z4594,Z782,Z782⟩,⟨(R u126 Z1544 126),(R Z5658 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2300 46),(R Z7150 u116 116),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3378,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1597 127),Z5693,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7230,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3610,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,Z4891,Z1047,Z1047⟩,⟨Z1792,Z5819,Z1792,Z1792⟩,⟨Z2619,(R Z7510 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z396 1),Z3832,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1209 84),(R (R Z5019 u78 78) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1937,(R Z6808 u28 28),Z1937,Z1937⟩,⟨Z2852,(R Z7810 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z580,Z4362,Z580,Z580⟩,⟨Z1388,(R Z5468 u106 106),Z1388,Z1388⟩,⟨Z2194,(R Z6972 u28 28),Z2194,Z2194⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z4789 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1652,(R Z5719 u102 102),Z1652,Z1652⟩,⟨(R u127 Z2435 127),(R Z7268 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3649,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4946 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1819,Z6602,Z1819,Z1819⟩,⟨(R Z2664 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z453,Z3939,Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z5054 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),(R Z6847 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2878,(R (R Z7851 u108 108) u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4494,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u84 Z1434 84),(R Z5543 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2239 u108 108),Z7042,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5750 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7333 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z322 71),Z3729,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z4972 u78 78),Z1129,Z1129⟩,⟨Z1835,Z6733,Z1835,Z1835⟩,⟨Z2738,(R (R Z7693 u28 28) u108 108),Z2738,Z2738⟩⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5270 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6885,Z2061,Z2061⟩,(R Z2929 u116 116)⟩,⟨⟨(R u7 Z719 7),(R Z4554 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,(R Z5611 u106 106),Z1487,Z1487⟩,⟨Z2256,Z7107,Z2256,Z2256⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨Z141,Z3546,Z141,Z141⟩,⟨(R u84 Z1004 84),(R Z4862 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1741,(R Z5776 u106 106),Z1741,Z1741⟩,⟨(R u121 Z2550 121),(R Z7413 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3799,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5002 u78 78) u102 102) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1893,(R Z6760 u108 108),Z1893,Z1893⟩,⟨(R u126 Z2807 126),(R (R Z7750 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z546,Z4234,Z546,Z546⟩,⟨(R Z1365 u28 28),(R Z5379 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2097 57),Z6905,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z802,Z4606,Z802,Z802⟩,⟨Z1558,(R Z5664 u106 106),Z1558,Z1558⟩,⟨Z2332,Z7162,Z2332,Z2332⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3339,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z807 u78 78) u79 79),Z4634,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R Z1578 u63 63),(R Z5669 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7182,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨(R Z165 u20 20),Z3564,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),Z4868,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1762 u106 106),(R Z5784 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z7451 u28 28) u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z3806,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1177,(R (R Z5007 u78 78) u102 102),Z1177,Z1177⟩,⟨Z1914,Z6767,Z1914,Z1914⟩,⟨Z2825,(R (R Z7763 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z553,Z4278,Z553,Z553⟩,⟨Z1373,(R Z5433 u106 106),Z1373,Z1373⟩,⟨(R u121 Z2125 121),Z6919,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3386,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4745 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2412,(R Z7244 u108 108),Z2412,Z2412⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3619,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1064,(R Z4923 u78 78),Z1064,Z1064⟩,⟨Z1799,Z5844,Z1799,Z1799⟩,⟨Z2651,(R (R Z7562 u108 108) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z422 65),Z3859,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z5031 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1986 7),Z6832,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2858,(R Z7825 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R Z595 u108 108),(R Z4426 u102 102),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2207,Z6987,Z2207,Z2207⟩,Z3071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3445,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4797,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1658,(R Z5728 u102 102),Z1658,Z1658⟩,⟨(R Z2449 u79 79),(R (R Z7288 u108 108) u116 116),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u7 Z308 7),Z3670,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,(R (R Z4955 u78 78) u102 102),Z1105,Z1105⟩,⟨Z1824,Z6713,Z1824,Z1824⟩,⟨Z2671,(R Z7627 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z464,Z3996,Z464,Z464⟩,⟨(R u121 Z1268 121),(R Z5225 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z6864,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z657,(R (R Z4514 u102 102) u106 106),Z657,Z657⟩,⟨Z1447,Z5559,Z1447,Z1447⟩,⟨Z2245,Z7055,Z2245,Z2245⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3505,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4844,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1712,(R Z5757 u106 106),Z1712,Z1712⟩,⟨(R u57 Z2509 57),Z7347,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z332 71),Z3753,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z4982 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1848,(R Z6744 u108 108),Z1848,Z1848⟩,⟨Z2757,(R (R Z7728 u108 108) u116 116),Z2757,Z2757⟩⟩,⟨⟨Z518,(R (R Z4081 u78 78) u106 106),Z518,Z518⟩,⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2075,Z6890,Z2075,Z2075⟩,(R u57 Z2947 57)⟩,⟨⟨Z758,(R Z4570 u106 106),Z758,Z758⟩,⟨(R Z1498 u125 125),Z5623,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,(R Z7124 u108 108),Z2261,Z2261⟩,(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3355,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4674,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1583 127),Z5677,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7200 u116 116),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3572,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4872,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1770,Z5791,Z1770,Z1770⟩,⟨Z2605,(R Z7466 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1197,(R (R Z5012 u78 78) u106 106),Z1197,Z1197⟩,⟨Z1923,(R Z6775 u108 108),Z1923,Z1923⟩,⟨Z2832,(R Z7778 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z561,(R Z4330 u106 106),Z561,Z561⟩,⟨Z1378,(R Z5456 u102 102),Z1378,Z1378⟩,⟨(R u46 Z2141 46),Z6927,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4768,Z873,Z873⟩,⟨Z1638,(R (R Z5710 u102 102) u106 106),Z1638,Z1638⟩,⟨(R Z2426 u63 63),(R (R Z7253 u28 28) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z268,Z3635,Z268,Z268⟩,⟨Z1074,(R Z4928 u78 78),Z1074,Z1074⟩,⟨Z1808,Z5866,Z1808,Z1808⟩,⟨Z2657,(R Z7588 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z430 65),Z3863,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1224,(R Z5040 u78 78),Z1224,Z1224⟩,⟨(R u7 Z1993 7),Z6838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,(R Z7830 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z599,Z4443,Z599,Z599⟩,⟨(R u84 Z1425 84),Z5484,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2232,(R Z6996 u28 28),Z2232,Z2232⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3469,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z4811,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1668 1),(R Z5735 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z7319,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3692,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1116,(R Z4960 u78 78),Z1116,Z1116⟩,⟨Z1828,Z6720,Z1828,Z1828⟩,⟨Z2678,(R Z7641 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4010 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 Z1276 121),Z5251,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,(R Z6874 u108 108),Z2042,Z2042⟩,Z2914⟩,⟨⟨(R u46 Z667 46),(R Z4524 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5592,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2249,Z7063,Z2249,Z2249⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3521,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R Z4851 u102 102),Z961,Z961⟩,⟨Z1726,(R Z5763 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2535 121),(R Z7373 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3776,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),(R Z4988 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1867 u116 116),Z6752,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2766 u125 125),(R Z7738 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z529,(R Z4086 u78 78),Z529,Z529⟩,⟨Z1340,Z5361,Z1340,Z1340⟩,⟨(R Z2079 u102 102),Z6894,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u121 Z2952 121)⟩,⟨⟨Z777,(R Z4584 u106 106),Z777,Z777⟩,⟨(R u126 Z1535 126),(R Z5654 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2267,(R Z7141 u108 108),Z2267,Z2267⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3373,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4698,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z5684,Z1590,Z1590⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z7217 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u84 Z187 84),Z3593,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1038,Z4878,Z1038,Z1038⟩,⟨Z1789,Z5814,Z1789,Z1789⟩,⟨Z2611,(R Z7491 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z387,Z3828,Z387,Z387⟩,⟨(R Z1205 u20 20),(R (R Z5016 u78 78) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1931,(R Z6789 u108 108),Z1931,Z1931⟩,⟨(R Z2849 u63 63),(R Z7799 u108 108),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z574,Z4346,Z574,Z574⟩,⟨Z1385,(R Z5465 u106 106),Z1385,Z1385⟩,⟨(R u46 Z2154 46),(R Z6957 u116 116),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4779,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1644,(R (R Z5714 u102 102) u106 106),Z1644,Z1644⟩,⟨(R u127 Z2430 127),(R Z7261 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R Z294 u78 78),Z3644,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1079,(R (R Z4941 u78 78) u102 102),Z1079,Z1079⟩,⟨Z1816,(R Z6014 u108 108),Z1816,Z1816⟩,⟨(R Z2661 u116 116),(R Z7592 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z446,Z3875,Z446,Z446⟩,⟨Z1228,(R Z5047 u78 78),Z1228,Z1228⟩,⟨(R u71 Z2007 71),(R Z6843 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2868 127),(R (R Z7844 u108 108) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z644,Z4478,Z644,Z644⟩,⟨(R u84 Z1431 84),(R (R Z5532 u102 102) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2236 u108 108),Z7039,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3475,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z4829,Z935,Z935⟩,⟨(R u65 Z1694 65),(R Z5741 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z7327,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z318 71),Z3708,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,(R (R Z4968 u78 78) u102 102),Z1125,Z1125⟩,⟨Z1832,Z6730,Z1832,Z1832⟩,⟨(R Z2692 u20 20),(R Z7671 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4026,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1282,(R Z5261 u102 102),Z1282,Z1282⟩,⟨Z2053,(R Z6880 u108 108),Z2053,Z2053⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z713 7),(R Z4535 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1481,(R Z5601 u102 102),Z1481,Z1481⟩,⟨Z2253,(R Z7080 u116 116),Z2253,Z2253⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),(R Z4859 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨(R u121 Z2544 121),Z7391,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z4995 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R Z2771 u125 125),(R (R Z7744 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z543,(R Z4210 u102 102),Z543,Z543⟩,⟨Z1361,(R Z5376 u106 106),Z1361,Z1361⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,(R u121 Z2957 121)⟩,⟨⟨Z783,Z4596,Z783,Z783⟩,⟨Z1553,(R Z5660 u102 102),Z1553,Z1553⟩,⟨(R u46 Z2302 46),(R Z7154 u108 108),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4734 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1600 u79 79),Z5695,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7233,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,Z4892,Z1049,Z1049⟩,⟨Z1793,Z5820,Z1793,Z1793⟩,⟨Z2620,(R Z7518 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1212,(R Z5021 u78 78),Z1212,Z1212⟩,⟨(R u46 Z1939 46),(R Z6814 u108 108),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 Z2853 127),(R (R Z7813 u108 108) u116 116),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z583,Z4372,Z583,Z583⟩,⟨Z1389,(R Z5469 u106 106),Z1389,Z1389⟩,⟨Z2196,Z6977,Z2196,Z2196⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨Z35,Z3430,Z35,Z35⟩,⟨(R u84 Z894 84),Z4790,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1653,(R Z5722 u102 102),Z1653,Z1653⟩,⟨Z2438,(R Z7274 u108 108),Z2438,Z2438⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3651,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4947 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1820,(R Z6614 u108 108),Z1820,Z1820⟩,⟨Z2665,(R Z7596 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z456,(R Z3974 u78 78),Z456,Z456⟩,⟨(R u57 Z1244 57),(R Z5198 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2884⟩,⟨⟨(R Z651 u79 79),Z4498,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u84 Z1437 84),(R Z5544 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2240 u108 108),(R Z7043 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u126 Z3203 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3498,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z4838 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5753 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7337,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z325 71),Z3732,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z4973 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1836,Z6737,Z1836,Z1836⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7708 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5271 u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2062,Z6886,Z2062,Z2062⟩,(R Z2930 u116 116)⟩,⟨⟨(R u7 Z720 7),(R Z4556 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1490,(R Z5613 u106 106),Z1490,Z1490⟩,⟨Z2257,(R Z7108 u28 28),Z2257,Z2257⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨Z156,Z3547,Z156,Z156⟩,⟨(R u84 Z1007 84),(R Z4863 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1754,(R Z5779 u106 106),Z1754,Z1754⟩,⟨(R u121 Z2551 121),Z7418,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3800,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z5003 u78 78) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1894,Z6763,Z1894,Z1894⟩,⟨(R u126 Z2809 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z547,Z4246,Z547,Z547⟩,⟨Z1368,(R Z5380 u106 106),Z1368,Z1368⟩,⟨(R u57 Z2099 57),Z6906,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z803,Z4610,Z803,Z803⟩,⟨Z1559,(R Z5665 u106 106),Z1559,Z1559⟩,⟨Z2334,Z7166,Z2334,Z2334⟩,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z808 u78 78) u79 79),Z4636,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R Z1579 u63 63),(R Z5670 u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7183,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z3566,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4869,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5786 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7457 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z365 71),Z3818,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1182,(R (R Z5008 u78 78) u102 102),Z1182,Z1182⟩,⟨(R Z1919 u102 102),Z6768,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2826,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z555,Z4294,Z555,Z555⟩,⟨Z1375,Z5434,Z1375,Z1375⟩,⟨(R u121 Z2126 121),Z6920,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3020 57)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3388,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z4746 u78 78),Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5705,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z7247,Z2423,Z2423⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3620,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z4925 u78 78),Z1070,Z1070⟩,⟨Z1802,Z5854,Z1802,Z1802⟩,⟨Z2652,(R Z7568 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z424 65),Z3860,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z5036 u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1987 7),Z6834,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 Z2859 127),(R Z7827 u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4430 u106 106),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1421,Z5479,Z1421,Z1421⟩,⟨Z2226,(R Z6988 u108 108),Z2226,Z2226⟩,Z3079⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3446,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z903 84),(R Z4803 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1659,(R Z5729 u102 102),Z1659,Z1659⟩,⟨Z2454,(R Z7290 u116 116),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z309 7),Z3689,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,(R (R Z4956 u78 78) u106 106),Z1107,Z1107⟩,⟨Z1825,Z6714,Z1825,Z1825⟩,⟨Z2672,(R (R Z7628 u108 108) u116 116),Z2672,Z2672⟩⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,⟨(R u121 Z1270 121),Z5227,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),(R Z6865 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u46 Z659 46),(R (R Z4515 u102 102) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1458,Z5560,Z1458,Z1458⟩,⟨Z2246,Z7056,Z2246,Z2246⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨Z87,Z3506,Z87,Z87⟩,⟨(R u84 Z950 84),Z4846,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1718,(R Z5758 u106 106),Z1718,Z1718⟩,⟨(R u57 Z2512 57),Z7348,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3754,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1143 7),(R Z4984 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1851,(R Z6746 u116 116),Z1851,Z1851⟩,⟨Z2758,(R Z7729 u108 108),Z2758,Z2758⟩⟩,⟨⟨Z519,(R (R Z4082 u78 78) u106 106),Z519,Z519⟩,⟨Z1337,Z5285,Z1337,Z1337⟩,⟨Z2076,(R Z6891 u28 28),Z2076,Z2076⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z769,(R Z4571 u106 106),Z769,Z769⟩,⟨(R Z1499 u125 125),Z5626,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2262,Z7127,Z2262,Z2262⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3357,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4678,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1584,Z5678,Z1584,Z1584⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7203,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u84 Z184 84),Z3579,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4873,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1773,Z5792,Z1773,Z1773⟩,⟨(R Z2607 u116 116),(R Z7470 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1198,(R (R Z5013 u78 78) u106 106),Z1198,Z1198⟩,⟨Z1925,Z6778,Z1925,Z1925⟩,⟨Z2838,(R Z7780 u116 116),Z2838,Z2838⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨Z1379,(R Z5458 u102 102),Z1379,Z1379⟩,⟨(R u46 Z2147 46),Z6931,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3415,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z4772,Z882,Z882⟩,⟨Z1640,(R (R Z5711 u102 102) u106 106),Z1640,Z1640⟩,⟨(R Z2427 u63 63),(R Z7254 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z269,Z3637,Z269,Z269⟩,⟨Z1075,(R Z4931 u78 78),Z1075,Z1075⟩,⟨Z1813,(R Z5990 u28 28),Z1813,Z1813⟩,⟨Z2658,(R Z7589 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z431 65),Z3864,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1225 84),(R Z5042 u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),(R Z6839 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,(R Z7832 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z620,(R Z4470 u102 102),Z620,Z620⟩,⟨Z1427,Z5495,Z1427,Z1427⟩,⟨Z2233,(R (R Z6997 u28 28) u108 108),Z2233,Z2233⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z910,(R Z4816 u106 106),Z910,Z910⟩,⟨(R u1 Z1672 1),(R Z5736 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u46 Z2465 46),Z7321,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u7 Z315 7),Z3694,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1118,(R Z4962 u78 78),Z1118,Z1118⟩,⟨Z1829,Z6724,Z1829,Z1829⟩,⟨Z2680,(R (R Z7648 u28 28) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4014,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u121 Z1277 121),Z5253,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z6876 u116 116),Z2044,Z2044⟩,Z2920⟩,⟨⟨(R u46 Z670 46),(R Z4526 u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5595,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2250,(R Z7064 u108 108),Z2250,Z2250⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3522,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z4852 u102 102),Z969,Z969⟩,⟨Z1728,(R Z5765 u106 106),Z1728,Z1728⟩,⟨(R u121 Z2538 121),(R Z7375 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3778,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R (R Z4991 u78 78) u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6753,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2767 u125 125),(R (R Z7739 u28 28) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z535,(R Z4102 u78 78),Z535,Z535⟩,⟨Z1341,(R (R Z5363 u102 102) u106 106),Z1341,Z1341⟩,⟨(R Z2080 u102 102),Z6895,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z2953 121)⟩,⟨⟨Z779,Z4590,Z779,Z779⟩,⟨(R u126 Z1539 126),(R Z5656 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2268,Z7145,Z2268,Z2268⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3375,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1592 127),Z5690,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7223 u108 108),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z189,Z3606,Z189,Z189⟩,⟨Z1044,Z4879,Z1044,Z1044⟩,⟨Z1790,Z5817,Z1790,Z1790⟩,⟨(R Z2612 u116 116),(R Z7502 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R (R Z5017 u78 78) u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z1933 46),(R Z6791 u116 116),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2850 u63 63),(R Z7801 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z577,Z4350,Z577,Z577⟩,⟨Z1386,(R Z5466 u106 106),Z1386,Z1386⟩,⟨(R Z2160 u58 58),(R Z6961 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),Z4782,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1646,(R (R Z5715 u102 102) u106 106),Z1646,Z1646⟩,⟨Z2432,(R Z7263 u116 116),Z2432,Z2432⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3645,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1082,(R (R Z4942 u78 78) u106 106),Z1082,Z1082⟩,⟨Z1817,Z6030,Z1817,Z1817⟩,⟨(R Z2662 u116 116),(R (R Z7593 u28 28) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z450,Z3881,Z450,Z450⟩,⟨Z1232,(R Z5048 u78 78),Z1232,Z1232⟩,⟨(R u71 Z2010 71),(R (R Z6844 u28 28) u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2869 127),(R Z7845 u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4485,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1432,(R Z5539 u102 102),Z1432,Z1432⟩,⟨(R Z2237 u108 108),Z7040,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4830,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5744 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,Z7331,Z2500,Z2500⟩⟩,⟨⟨(R u71 Z319 71),Z3725,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,(R (R Z4969 u78 78) u106 106),Z1126,Z1126⟩,⟨Z1833,Z6731,Z1833,Z1833⟩,⟨Z2719,(R Z7678 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z493,Z4030,Z493,Z493⟩,⟨Z1288,(R Z5268 u106 106),Z1288,Z1288⟩,⟨Z2055,(R Z6881 u116 116),Z2055,Z2055⟩,(R Z2927 u116 116)⟩,⟨⟨(R u7 Z714 7),(R Z4542 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1484,(R Z5608 u106 106),Z1484,Z1484⟩,⟨Z2254,(R Z7097 u28 28),Z2254,Z2254⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3534,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),(R Z4860 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1736,(R Z5774 u106 106),Z1736,Z1736⟩,⟨(R u121 Z2547 121),(R (R Z7393 u108 108) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3789,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),(R Z4999 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1874,Z6758,Z1874,Z1874⟩,⟨(R u126 Z2800 126),(R (R Z7746 u28 28) u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4214 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1363 u28 28),(R Z5377 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2086 57),(R Z6899 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2961 121)⟩,⟨⟨Z784,Z4598,Z784,Z784⟩,⟨Z1554,(R Z5661 u102 102),Z1554,Z1554⟩,⟨(R u46 Z2304 46),(R Z7156 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3382,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4739 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7234 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4896,Z1053,Z1053⟩,⟨Z1794,Z5823,Z1794,Z1794⟩,⟨Z2623,(R Z7520 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1213 84),(R Z5023 u78 78),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,Z6818,Z1977,Z1977⟩,⟨Z2854,(R Z7814 u108 108),Z2854,Z2854⟩⟩,⟨⟨Z584,(R Z4382 u106 106),Z584,Z584⟩,⟨Z1390,(R Z5470 u106 106),Z1390,Z1390⟩,⟨Z2198,(R Z6978 u108 108),Z2198,Z2198⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z895,Z4793,Z895,Z895⟩,⟨Z1654,(R Z5725 u102 102),Z1654,Z1654⟩,⟨(R u127 Z2439 127),(R Z7276 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3661,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4949 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1821,(R Z6638 u108 108),Z1821,Z1821⟩,⟨Z2667,(R Z7608 u108 108),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,⟨(R u57 Z1245 57),(R Z5212 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2018 71),Z6858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2885⟩,⟨⟨Z653,Z4502,Z653,Z653⟩,⟨(R u84 Z1438 84),(R Z5545 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2241,Z7048,Z2241,Z2241⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3500,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z4839 u106 106),Z943,Z943⟩,⟨(R u65 Z1703 65),(R Z5754 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u110 110),Z7338,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u71 Z326 71),Z3742,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z4979 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1837,(R Z6738 u28 28),Z1837,Z1837⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7714 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z514,(R Z4058 u78 78),Z514,Z514⟩,⟨Z1322,(R Z5273 u106 106),Z1322,Z1322⟩,⟨Z2064,Z6887,Z2064,Z2064⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z722 7),(R Z4562 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u125 125),(R Z5614 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2258,Z7113,Z2258,Z2258⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3548,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4864 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5780 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2556,(R Z7419 u108 108),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z361 71),Z3801,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),(R (R Z5004 u78 78) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1897,Z6764,Z1897,Z1897⟩,⟨(R u126 Z2813 126),(R Z7753 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z548,Z4266,Z548,Z548⟩,⟨Z1369,Z5387,Z1369,Z1369⟩,⟨Z2105,Z6911,Z2105,Z2105⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z804,Z4614,Z804,Z804⟩,⟨Z1564,(R Z5666 u106 106),Z1564,Z1564⟩,⟨Z2336,(R (R Z7168 u108 108) u116 116),Z2336,Z2336⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z809 u79 79),Z4666,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1580,Z5672,Z1580,Z1580⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7192 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R u84 Z181 84),Z3568,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4870,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5789,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7459 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z366 71),Z3821,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1184,(R (R Z5009 u78 78) u102 102),Z1184,Z1184⟩,⟨(R Z1920 u102 102),Z6772,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2828,(R (R Z7768 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z557,Z4306,Z557,Z557⟩,⟨Z1376,Z5446,Z1376,Z1376⟩,⟨(R u121 Z2128 121),(R Z6922 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3021 57)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3390,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z4748 u78 78),Z864,Z864⟩,⟨Z1633,(R (R Z5708 u102 102) u106 106),Z1633,Z1633⟩,⟨(R Z2424 u63 63),(R Z7248 u28 28),(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨Z247,Z3632,Z247,Z247⟩,⟨Z1072,(R (R Z4926 u78 78) u102 102),Z1072,Z1072⟩,⟨Z1803,Z5855,Z1803,Z1803⟩,⟨Z2655,(R Z7578 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z427 65),Z3861,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z5038 u78 78),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1990 7),(R Z6835 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2860 127),(R (R Z7828 u108 108) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4437,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1422 84),Z5481,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2228,(R Z6990 u116 116),Z2228,Z2228⟩,(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3447,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4804,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),(R Z5732 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z7297 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u7 Z310 7),Z3690,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,(R Z4957 u78 78),Z1108,Z1108⟩,⟨Z1826,Z6715,Z1826,Z1826⟩,⟨Z2674,(R Z7633 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z480,Z4002,Z480,Z480⟩,⟨(R u121 Z1271 121),Z5231,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6866,Z2030,Z2030⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z663,(R (R Z4516 u102 102) u106 106),Z663,Z663⟩,⟨Z1461,(R Z5588 u106 106),Z1461,Z1461⟩,⟨Z2247,Z7057,Z2247,Z2247⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨Z88,Z3517,Z88,Z88⟩,⟨(R u84 Z952 84),Z4847,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1723,(R Z5759 u106 106),Z1723,Z1723⟩,⟨(R u57 Z2518 57),(R Z7349 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R u7 Z1145 7),(R Z4985 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1857,Z6748,Z1857,Z1857⟩,⟨Z2761,(R Z7734 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z522,(R (R Z4083 u78 78) u106 106),Z522,Z522⟩,⟨Z1338,(R Z5353 u106 106),Z1338,Z1338⟩,⟨(R Z2077 u102 102),Z6892,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u121 Z2949 121)⟩,⟨⟨Z770,(R Z4578 u106 106),Z770,Z770⟩,⟨(R u126 Z1530 126),Z5628,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2264,(R Z7130 u28 28),Z2264,Z2264⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3359,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4682,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1586 127),Z5680,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7204,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z185,Z3589,Z185,Z185⟩,⟨Z1023,Z4874,Z1023,Z1023⟩,⟨Z1787,Z5800,Z1787,Z1787⟩,⟨(R Z2608 u116 116),(R Z7472 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,(R (R Z5014 u78 78) u106 106),Z1202,Z1202⟩,⟨(R u46 Z1926 46),(R Z6783 u28 28),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2847 u63 63),(R (R Z7792 u108 108) u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R Z572 u28 28),Z4338,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1381,(R Z5460 u102 102),Z1381,Z1381⟩,⟨(R u46 Z2149 46),(R Z6936 u28 28),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,(R Z4774 u106 106),Z884,Z884⟩,⟨Z1641,(R (R Z5712 u102 102) u106 106),Z1641,Z1641⟩,⟨Z2428,(R (R Z7255 u28 28) u116 116),Z2428,Z2428⟩⟩,⟨⟨Z270,Z3641,Z270,Z270⟩,⟨Z1076,(R Z4933 u78 78),Z1076,Z1076⟩,⟨Z1814,Z5998,Z1814,Z1814⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨(R u84 Z1226 84),(R Z5043 u78 78),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1996 7),(R Z6840 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2865 127),(R Z7837 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z621,(R Z4473 u106 106),Z621,Z621⟩,⟨(R u84 Z1428 84),Z5506,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2234,(R (R Z7032 u108 108) u116 116),Z2234,Z2234⟩,(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3471,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z4817,Z915,Z915⟩,⟨(R u65 Z1689 65),(R Z5738 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z7322 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R u7 Z316 7),Z3696,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R Z4963 u78 78),Z1123,Z1123⟩,⟨Z1830,Z6726,Z1830,Z1830⟩,⟨Z2683,(R Z7663 u108 108),Z2683,Z2683⟩⟩,⟨⟨(R Z490 u106 106),Z4018,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1279 121),Z5255,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2047,(R Z6878 u108 108),Z2047,Z2047⟩,Z2924⟩,⟨⟨(R u7 Z707 7),(R Z4530 u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,(R (R Z5598 u102 102) u106 106),Z1475,Z1475⟩,⟨Z2251,(R Z7072 u28 28),Z2251,Z2251⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z4853 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1729,(R Z5769 u106 106),Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R Z7388 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3780,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),(R (R Z4992 u78 78) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6754 u28 28),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R Z7741 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4114 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1355,(R Z5366 u102 102),Z1355,Z1355⟩,⟨Z2081,Z6896,Z2081,Z2081⟩,(R u121 Z2955 121)⟩,⟨⟨Z780,Z4592,Z780,Z780⟩,⟨(R u126 Z1541 126),(R Z5657 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,(R Z7148 u108 108),Z2295,Z2295⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3376,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4710,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1594 127),Z5691,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7227,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3609,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,Z4887,Z1046,Z1046⟩,⟨Z1791,Z5818,Z1791,Z1791⟩,⟨Z2613,(R Z7508 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1208 u20 20),(R (R Z5018 u78 78) u106 106),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u46 Z1935 46),(R Z6802 u108 108),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2851 u63 63),(R Z7808 u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z578,Z4358,Z578,Z578⟩,⟨Z1387,(R Z5467 u106 106),Z1387,Z1387⟩,⟨Z2189,Z6971,Z2189,Z2189⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z4787,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1649,(R Z5717 u102 102),Z1649,Z1649⟩,⟨(R u127 Z2433 127),Z7267,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3647,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1088,(R Z4945 u78 78),Z1088,Z1088⟩,⟨Z1818,(R Z6410 u28 28),Z1818,Z1818⟩,⟨(R Z2663 u116 116),(R Z7594 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z452,(R Z3898 u78 78),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z5052 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2874,(R (R Z7849 u108 108) u116 116),Z2874,Z2874⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4490,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1433,(R Z5542 u106 106),Z1433,Z1433⟩,⟨(R Z2238 u108 108),Z7041,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4835,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5745 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7332,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z321 71),Z3727,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R Z4971 u78 78),Z1128,Z1128⟩,⟨Z1834,Z6732,Z1834,Z1834⟩,⟨Z2735,(R (R Z7683 u108 108) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5269 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2056,Z6884,Z2056,Z2056⟩,Z2928⟩,⟨⟨(R u7 Z716 7),(R Z4546 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1485,(R Z5609 u106 106),Z1485,Z1485⟩,⟨Z2255,(R Z7103 u108 108),Z2255,Z2255⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3545,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1002 84),(R Z4861 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1738,(R Z5775 u106 106),Z1738,Z1738⟩,⟨(R u121 Z2548 121),(R Z7394 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3795,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R Z5000 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1885,Z6759,Z1885,Z1885⟩,⟨(R u126 Z2803 126),(R Z7749 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4218,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1364 u28 28),(R Z5378 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2962 121)⟩,⟨⟨Z801,Z4602,Z801,Z801⟩,⟨Z1556,(R Z5663 u106 106),Z1556,Z1556⟩,⟨Z2310,Z7158,Z2310,Z2310⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3384,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4740 u78 78) u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,Z5698,Z1614,Z1614⟩,⟨(R u46 Z2370 46),Z7240,(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3614,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,Z4901,Z1058,Z1058⟩,⟨Z1796,Z5828,Z1796,Z1796⟩,⟨Z2632,(R (R Z7529 u28 28) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),(R Z5026 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),Z6824,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,(R Z7821 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z589,Z4386,Z589,Z589⟩,⟨Z1391,(R Z5471 u106 106),Z1391,Z1391⟩,⟨Z2200,(R Z6980 u116 116),Z2200,Z2200⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3441,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z899,Z4794,Z899,Z899⟩,⟨Z1655,(R Z5726 u102 102),Z1655,Z1655⟩,⟨(R u127 Z2441 127),(R Z7283 u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3663,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z4950 u78 78),Z1103,Z1103⟩,⟨Z1822,(R Z6646 u116 116),Z1822,Z1822⟩,⟨Z2668,(R Z7614 u108 108),Z2668,Z2668⟩⟩,⟨⟨Z461,Z3986,Z461,Z461⟩,⟨(R u57 Z1248 57),Z5214,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z6859 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2888⟩,⟨⟨Z654,Z4506,Z654,Z654⟩,⟨(R u84 Z1440 84),(R Z5548 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2243,(R Z7049 u108 108),Z2243,Z2243⟩,(R u126 Z3206 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3501,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z4840,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1704 65),(R Z5755 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7339 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z328 71),Z3750,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1137 7),(R (R Z4980 u78 78) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1838,Z6740,Z1838,Z1838⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7716 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z515,(R (R Z4078 u78 78) u102 102),Z515,Z515⟩,⟨Z1326,(R Z5274 u106 106),Z1326,Z1326⟩,⟨Z2073,Z6888,Z2073,Z2073⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z723 7),(R Z4564 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u125 125),(R Z5615 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2259,Z7117,Z2259,Z2259⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨Z163,Z3550,Z163,Z163⟩,⟨(R u84 Z1010 84),(R Z4865 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5781 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2560,(R Z7421 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z362 71),Z3803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5005 u78 78) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1909,Z6765,Z1909,Z1909⟩,⟨(R u126 Z2816 126),(R (R Z7759 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z550,(R Z4272 u102 102),Z550,Z550⟩,⟨Z1370,Z5391,Z1370,Z1370⟩,⟨(R u121 Z2121 121),Z6912,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4616,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1574,(R Z5667 u106 106),Z1574,Z1574⟩,⟨Z2339,Z7176,Z2339,Z2339⟩,Z3335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37451 ok37451)
