import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s41048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 7010555464011580047382) (lf 57349)) (node (lf 10805813393) (lf 8264961085922410414108) (lf 1071978764487606342) (lf 10805813393)) (node (lf 4765294659) (lf 1008926169741606976) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 630578719991365640) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 81000834017446539126980612) (lf 3211601) (lf 6789149504627947126816) (lf 81000834017446539126980612)) (node (lf 7046897673) (lf 1053936877918748716) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 1035944470984310868) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996386) (lf 8560117987306438590472) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1220629) (lf 3416479) (lf 90165322760228) (lf 1220629)) (node (lf 7583703085) (lf 1008905281033994292) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 1130488178260787212) (lf 7449731143) (lf 7449731143)) (node (lf 110621361578709332567638062) (lf 6493992581253686394892) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 837756402579759250) (lf 125351036977163) (lf 882802288686039088) (lf 837756402579759250)) (node (lf 9076626847213796245654) (lf 1053942376819408950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 137999715713060) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056429) (lf 720657309608706068) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204359) (lf 3178801) (lf 8781505945485701529622) (lf 1204359)) (node (lf 1351717) (lf 85770363207708) (lf 1351717) (lf 1351717)) (node (lf 55531042021381) (lf 1080990361923141696) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181475939) (lf 6789077433839769534472) (lf 7181475939) (lf 7181475939))) (node (node (lf 385031) (lf 3342681) (lf 855771895499833376) (lf 385031)) (node (lf 128655344124076) (lf 1008900882987483180) (lf 128655344124076) (lf 128655344124076)) (node (lf 58829979623499) (lf 8486511200076538052698) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 1044909887320539144) (lf 15638257893) (lf 15638257893))) (node (node (lf 14295670933) (lf 94567060209708) (lf 7010555472807673069606) (lf 14295670933)) (node (lf 12550840499) (lf 8264979114614571089974) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 6789194529629104635916) (lf 7584210993) (lf 7584210993))) (node (node (lf 103914654638235) (lf 112158642372619) (lf 8191210153817619808312) (lf 103914654638235)) (node (lf 172627285393434) (lf 8633995063081749282874) (lf 172627285393434) (lf 172627285393434)) (node (lf 12765570287405265141786) (lf 1130534359494672422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 794689) (lf 747678907909849108) (lf 794689) (lf 794689)))) (node (node (node (lf 9463472261) (lf 3227961) (lf 6125057707475405668378) (lf 9463472261)) (node (lf 1026919682161262724) (lf 8634085118581622439964) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311429) (lf 8634058121173113978952) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 6493992579054663139336) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187857) (lf 3424613) (lf 6789149506826970382372) (lf 1187857)) (node (lf 12684992653) (lf 8264979113515059462196) (lf 12684992653) (lf 12684992653)) (node (lf 1053955576194228418) (lf 1035951068054077536) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545429098570) (lf 6789068428839538032652) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7896026205551422750854) (lf 1080962874132037643) (lf 855775193363628070) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 100064014368822) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 137998776270870) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056439) (lf 855760900920426508) (lf 2056439) (lf 2056439))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 999900278654894136) (lf 2214846487)) (node (lf 12684992669) (lf 1080966173606936634) (lf 12684992669) (lf 12684992669)) (node (lf 14832853197) (lf 1130514569895690302) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 7453367392674450538516) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3162439) (lf 8560145018799807512602) (lf 1237127)) (node (lf 7046750245) (lf 6863008545114027376684) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 8855446073854818779212) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 747672310840082440) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879587985) (lf 3162479) (lf 7010591500505180471332) (lf 11879587985)) (node (lf 7449600047) (lf 8633977045384704884788) (lf 7449600047) (lf 7449600047)) (node (lf 130305886822541) (lf 1130491476527284232) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 7231817308207136849932) (lf 15906676909) (lf 15906676909))) (node (node (lf 101165808386184) (lf 102258876825611) (lf 1071947978161913894) (lf 101165808386184)) (node (lf 93696104703966975552176150) (lf 8486466144289054965814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1761367) (lf 1130531060154433562) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 675621313334919188) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095703) (lf 131950456062064) (lf 107757508804676) (lf 12819095703)) (node (lf 105015911309471) (lf 112158642372672) (lf 105015911309471) (lf 105015911309471)) (node (lf 105784551419033653416149022) (lf 1130534361910591562) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326229) (lf 6493992586751244533782) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 155655) (lf 3326241) (lf 8191147084731138834454) (lf 155655)) (node (lf 1335331) (lf 8264979100320919928860) (lf 122052099637328) (lf 1335331)) (node (lf 13624713411) (lf 1080983764853276736) (lf 13624713411) (lf 13624713411)) (node (lf 6510338081) (lf 6051198663690790535176) (lf 6510338081) (lf 6510338081))) (node (node (lf 112711552868493) (lf 3342673) (lf 747685504979615776) (lf 112711552868493)) (node (lf 10920940896786848202760) (lf 8265060173910305767468) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57730333745161) (lf 981902374967394390) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 855758701360300040) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801122309) (lf 810733698323546123) (lf 8191264186018032074788) (lf 46732801122309)) (node (lf 132503030833297) (lf 1026919679543509044) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845519) (lf 1130500272888872972) (lf 16040845519) (lf 16040845519)) (node (lf 132507192090799) (lf 7453223273088327909388) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981886983952621714) (lf 131948912050183) (lf 96762929397808) (lf 981886983952621714)) (node (lf 35737953558581) (lf 954865381221597242) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1130531060825522212) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941693) (lf 6493992585651732906004) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597587) (lf 3375413) (lf 82469278236694) (lf 1597587)) (node (lf 6778429477) (lf 8265060165114212745244) (lf 6778429477) (lf 6778429477)) (node (lf 117111478853827) (lf 131949851967552) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772459235) (lf 5903651732698609958920) (lf 15772459235) (lf 15772459235))) (node (node (lf 81605370723245044590002182) (lf 3490139) (lf 882793493264105504) (lf 81605370723245044590002182)) (node (lf 26941055082509) (lf 1035922480751755308) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 8634103167064992415834) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 999873890375827464) (lf 15638257865) (lf 15638257865))) (node (node (lf 10256632915856606773254) (lf 1026915279751708683) (lf 792724799788285990) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 8855274924974350483510) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 137998642118676) (lf 6107619411) (lf 6107619411)) (node (lf 132507192107185) (lf 792710506137124876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 103914654638221) (lf 1053958868151468043) (lf 882806687403638840) (lf 103914654638221)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733439131) (lf 1130514568956166192) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 792714902975676436) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 7010510430214329516058) (lf 10000375941)) (node (lf 3691307043) (lf 8634112140179386712092) (lf 3691307043) (lf 3691307043)) (node (lf 8412634141899923931268) (lf 8634085142770878251080) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 738665110377365512) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 5435957261) (lf 3359079) (lf 747687703466000420) (lf 5435957261)) (node (lf 130304007577765) (lf 954862082686713908) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 8855473108646722584676) (lf 1679437) (lf 1679437)) (node (lf 16040943843) (lf 7453151215494289850380) (lf 16040943843) (lf 16040943843))) (node (node (lf 10805764233) (lf 100059853537291) (lf 8560145025396877279270) (lf 10805764233)) (node (lf 846777897163571348) (lf 8043699250522946633782) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1531272257522516036) (lf 1130491477735243802) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 76971720097804) (lf 2056419) (lf 2056419))) (node (node (lf 4228112411) (lf 1026943867054456843) (lf 1044936275599753272) (lf 4228112411)) (node (lf 35738356244527) (lf 981894675969933376) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 1130531062570352702) (lf 15101304989) (lf 15101304989)) (node (lf 3260685) (lf 81369766608916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3293511) (lf 84668301574170) (lf 9740205138888510980100)) (node (lf 3825524745) (lf 8855256905078282829868) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 1035940072937799756) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 7231916385199915925512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812111379) (lf 3342703) (lf 8560118002699601379364) (lf 1812111379)) (node (lf 16040468655) (lf 8265096207105371308084) (lf 16040468655) (lf 16040468655)) (node (lf 1062970472097464460) (lf 1130504670667014152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856929895) (lf 693631314334793740) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738724379) (lf 102263037575179) (lf 7010591507102250238000) (lf 50031738724379)) (node (lf 105015777091751) (lf 981884782781349942) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775720983) (lf 1130500274231050272) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023607) (lf 6125012668180596998164) (lf 2023607) (lf 2023607))) (node (node (lf 1318945) (lf 774704902110019612) (lf 999906875724660804) (lf 1318945)) (node (lf 105015844126878) (lf 1026937269984591936) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025195727) (lf 138003608223832) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 738672806958759958) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3309863) (lf 828744800714293270) (lf 286739)) (node (lf 1351843) (lf 954848888547180572) (lf 1044957166320730200) (lf 1351843)) (node (lf 15235375299) (lf 1053965465221333056) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 666607516339306504) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 918820095555379332) (lf 3473749) (lf 792721501253402656) (lf 918820095555379332)) (node (lf 15772016813) (lf 8855392013067104190508) (lf 15772016813) (lf 15772016813)) (node (lf 13490487432) (lf 8855446079352376918102) (lf 13490487432) (lf 13490487432)) (node (lf 7047274597) (lf 882780298453483528) (lf 7047274597) (lf 7047274597))) (node (node (lf 12147925139) (lf 954848891969896476) (lf 999889283538616356) (lf 12147925139)) (node (lf 1080961229026328720) (lf 1053941277307781172) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53331750395977) (lf 137998105182220) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 8781388846397831544844) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 15944730714125) (lf 8456241163) (lf 96762929479728) (lf 15944730714125)) (node (lf 1405158271937331252) (lf 1026922976333267002) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549291054346977352) (lf 1130507971215212582) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8523604031) (lf 738671708655091732) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 6051252716781923729434) (lf 1409359877)) (node (lf 125906229436579) (lf 8265105201110486532124) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 8412634141893413404744) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 7010456377123196321800) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695889) (lf 3244383) (lf 87966836375584) (lf 1695889)) (node (lf 1351106279510409228) (lf 7379517383576880857140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 1035947769519194202) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145161) (lf 1044909887320686600) (lf 16175145161) (lf 16175145161))) (node (node (lf 84023517546408279781031942) (lf 819754097288069172) (lf 7231952430489609371686) (lf 84023517546408279781031942)) (node (lf 6863008549520194945170) (lf 954863182198341686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 1130491477466808342) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 7453313345080875483148) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6936696433977169445004) (lf 116556688949259) (lf 101160439038008) (lf 6936696433977169445004)) (node (lf 12819325083) (lf 8486511182484352008250) (lf 12819325083) (lf 12819325083)) (node (lf 122610245001371) (lf 1130507972423172152) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293443) (lf 828743700665794580) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3277119) (lf 792718202718519322) (lf 13221666949)) (node (lf 819750800901554310) (lf 1080949680932519964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 43435608825923) (lf 1035937873914544200) (lf 43435608825923) (lf 43435608825923)) (node (lf 128108474179749) (lf 8560027915313891016712) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3288604689) (lf 3539303) (lf 6789194542823244169252) (lf 3288604689)) (node (lf 130303739076749) (lf 1026919677798383668) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1080989263351119972) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177963) (lf 8559955859918876213260) (lf 16175177963) (lf 16175177963))) (node (node (lf 12416458901) (lf 1008906378532012043) (lf 882796792335859750) (lf 12416458901)) (node (lf 1499191) (lf 8855355989767643299894) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 1130504671874973722) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859763) (lf 8781559983183671934988) (lf 1859763) (lf 1859763))) (node (node (lf 6375858207) (lf 123153758814219) (lf 882809985938522174) (lf 6375858207)) (node (lf 69823350956063) (lf 1053952271081603136) (lf 69823350956063) (lf 69823350956063)) (node (lf 8265136760400524181660) (lf 16844980294) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244303) (lf 999880487445594132) (lf 3244303) (lf 3244303)))) (node (node (node (lf 900799099506311300) (lf 3195211) (lf 6493992592248802672672) (lf 900799099506311300)) (node (lf 3288637449) (lf 900814488306450476) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 8855401042256591503444) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563297027211302) (lf 792708307113869320) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 12013707411) (lf 3391859) (lf 8560145024297365651492) (lf 12013707411)) (node (lf 12819226791) (lf 963869284760207412) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 1130514566271811592) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 6125039685380314759180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 85232590957989897410068490) (lf 116553870213131) (lf 828759094365454384) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 1008906380545622070) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151174) (lf 1130514567882424352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577798329) (lf 693635711844433940) (lf 16577798329) (lf 16577798329))) (node (node (lf 10625756950164884652048) (lf 810733699129049116) (lf 111056043720774) (lf 10625756950164884652048)) (node (lf 35738356228129) (lf 116556688949312) (lf 35738356228129) (lf 35738356228129)) (node (lf 122610245099679) (lf 1130534363923857512) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 6789149499130388987926) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3375405) (lf 7231979443291280621590) (lf 1106053)) (node (lf 12013854883) (lf 1026906483658850332) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1053967664244621376) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101313184) (lf 8781316786604770230280) (lf 15101313184) (lf 15101313184))) (node (node (lf 253969) (lf 3490135) (lf 828750298272432160) (lf 253969)) (node (lf 15772115119) (lf 981879285223211052) (lf 15772115119) (lf 15772115119)) (node (lf 127556839309448) (lf 1035945570495938646) (lf 127556839309448) (lf 127556839309448)) (node (lf 7047258185) (lf 909801896486158344) (lf 7047258185) (lf 7047258185))) (node (node (lf 12147990677) (lf 1080949681536499740) (lf 1071946878650351652) (lf 12147990677)) (node (lf 3691421747) (lf 7527109351664846848054) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 1130488178797658132) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1076488969238724782) (lf 747674509326467084) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1279038238836817932) (lf 109959619084299) (lf 7231979461982978293816) (lf 1279038238836817932)) (node (lf 1531963) (lf 102263037624378) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 137999850012710) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1040481) (lf 6494001592850987663380) (lf 1040481) (lf 1040481)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 720660607472500762) (lf 2483134469)) (node (lf 125906229436549) (lf 8486484144393913319452) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 8634031099575349706824) (lf 117111478853765) (lf 117111478853765)) (node (lf 8634112179769926238370) (lf 720650711867850760) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433759) (lf 3514795) (lf 1044923081460219936) (lf 1433759)) (node (lf 15906250925) (lf 8486322028001467220020) (lf 15906250925) (lf 15906250925)) (node (lf 129207314800843) (lf 8486529217773582450784) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 5903624713299868942348) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12282224791) (lf 918833285130780683) (lf 828753596807315494) (lf 12282224791)) (node (lf 11363446580124630417428) (lf 1026920777310011446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569923) (lf 1130504671606538262) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 7231979437793722482700) (lf 811091) (lf 811091))) (node (node (lf 8117414155484147122316) (lf 1035945568885194763) (lf 1071957873766481976) (lf 8117414155484147122316)) (node (lf 12685107373) (lf 8855473085556978401338) (lf 12685107373) (lf 12685107373)) (node (lf 9224362949183415074970) (lf 138001058037816) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 855765298430066708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3195205) (lf 8560117997202043240474) (lf 188423)) (node (lf 8486322024707295297670) (lf 7896017206044386557996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 8265105227498765598796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 7231871349203642138632) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10805715085) (lf 3441003) (lf 792723699739787300) (lf 10805715085)) (node (lf 4228259887) (lf 98964502741044) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849541) (lf 1130480481410842632) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 675616915825278988) (lf 16175177957) (lf 16175177957))) (node (node (lf 87970997764232) (lf 1080963973643681803) (lf 1044926379994955814) (lf 87970997764232)) (node (lf 65425170178103) (lf 8634031089679745056822) (lf 65425170178103) (lf 65425170178103)) (node (lf 120960574963860) (lf 1130514567479771162) (lf 120960574963860) (lf 120960574963860)) (node (lf 8523800679) (lf 8781650055176219508748) (lf 8523800679) (lf 8523800679))) (node (node (lf 14966595743) (lf 125352782102539) (lf 999903577189695550) (lf 14966595743)) (node (lf 69823216672815) (lf 1026932871938015296) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701911) (lf 138002265931850) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 6789095455934860443670) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155085) (lf 3457357) (lf 738678304516898848) (lf 1155085)) (node (lf 7046733833) (lf 981879282807078956) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 8486511196778003169364) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 7231952413996934955016) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161207443) (lf 3252619) (lf 882795692824231972) (lf 14161207443)) (node (lf 3288719405) (lf 8412724202890844700724) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 1130531058946473992) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324303) (lf 720652911562194956) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 120409073885339) (lf 123151745286151) (lf 7231979457584931782704) (lf 120409073885339)) (node (lf 135801968320663) (lf 8634112154473037873206) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060220809366) (lf 1130534359092019232) (lf 122060220809366) (lf 122060220809366)) (node (lf 1900728) (lf 6125039689778361270292) (lf 1900728) (lf 1900728))) (node (node (lf 10625756967207516209168) (lf 810733703289798684) (lf 122052099571782) (lf 10625756967207516209168)) (node (lf 4362592289) (lf 1035945568885194816) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926708908190) (lf 6051162634893771505672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 747680007421476886) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 792716002487304214) (lf 90117)) (node (lf 15100813469) (lf 8855256896282189807644) (lf 111056580640842) (lf 15100813469)) (node (lf 5033730115) (lf 1026940568519524416) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 630578720528236552) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017453136398098442) (lf 3244369) (lf 7010510433512864399392) (lf 81000834017453136398098442)) (node (lf 10920724719606016802824) (lf 1080958476085624876) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333810761) (lf 1053958869493825620) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071984270166999206) (lf 8781478916191355863048) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 46732801122323) (lf 3383707) (lf 90165859631140) (lf 46732801122323)) (node (lf 7583834161) (lf 8486529193584326639668) (lf 7583834161) (lf 7583834161)) (node (lf 7449862223) (lf 1130491476795719692) (lf 7449862223) (lf 7449862223)) (node (lf 110621361578709332299202606) (lf 7010501415318493364236) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 981871590655615122) (lf 126452897726528) (lf 882802289357127728) (lf 981871590655615122)) (node (lf 9076653869361651826838) (lf 1080963974583681078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1130514568150859812) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056413) (lf 720657310145576980) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1335431) (lf 3244337) (lf 882787995034877974) (lf 1335431)) (node (lf 3557072931) (lf 8412616103305648078876) (lf 3557072931) (lf 3557072931)) (node (lf 97926090784102505085681668) (lf 126452293746752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 675614715594063880) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3359067) (lf 855771896036704288) (lf 385055)) (node (lf 128655344107682) (lf 8855464070661142249516) (lf 128655344107682) (lf 128655344107682)) (node (lf 58829979639883) (lf 8634085152666482901082) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608659657) (lf 909801896888844296) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 99516339626117) (lf 94562295316491) (lf 792724798580326438) (lf 99516339626117)) (node (lf 12148170915) (lf 8412553067204515938358) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1130507970007253012) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 792710504929165324) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86322065875085) (lf 963886877550231636) (lf 8781505964177399201848) (lf 86322065875085)) (node (lf 12819341499) (lf 918836587021303866) (lf 12819341499) (lf 12819341499)) (node (lf 122610379350219) (lf 1130504673351368752) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 8560036929110215540756) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 6493992588950267789338) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8855446047466539712540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 981894678385999944) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 6789140484234552836104) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1140957193) (lf 3457381) (lf 7010510435711887654948) (lf 1140957193)) (node (lf 15906218125) (lf 837768495193604148) (lf 15906218125) (lf 15906218125)) (node (lf 1053962173398221003) (lf 1053965466563592288) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16040960235) (lf 7010429357724455305228) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805764245) (lf 98964502642699) (lf 855775194034716710) (lf 10805764245)) (node (lf 101716973625493) (lf 8265042165009354391606) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 137998776336406) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023651) (lf 882782498147827724) (lf 2023651) (lf 2023651))) (node (node (lf 4228128799) (lf 1053962166686400523) (lf 1044936275599687736) (lf 4228128799)) (node (lf 851282596235411612) (lf 918844280247222336) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853149) (lf 138001460625470) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 882786896194338836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1368199) (lf 3211591) (lf 84667764621338) (lf 1368199)) (node (lf 3825606695) (lf 819749694476828716) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453701) (lf 1008918475173527628) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 8560036922513145774088) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 792721505079361672) (lf 3244399) (lf 828752496087728164) (lf 792721505079361672)) (node (lf 1450159) (lf 900818889976905780) (lf 1450159) (lf 1450159)) (node (lf 1062970472097464516) (lf 1130493675550572552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 693631313126834188) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 954865384644313146) (lf 999890383050309670) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 963870384271835190) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587207) (lf 1130534358689366042) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 675621313871790100) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 131949851967499) (lf 107758045675588) (lf 14966579351)) (node (lf 860289795624386718) (lf 963886874261880896) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658228184424664121374) (lf 138003608223824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162391) (lf 6789140491931134230550) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3359011) (lf 8781442895090918227990) (lf 155659)) (node (lf 2617548835) (lf 837755301054070812) (lf 127550328864848) (lf 2617548835)) (node (lf 14161584323) (lf 119855223881792) (lf 14161584323) (lf 14161584323)) (node (lf 6510288977) (lf 6124985639985762959368) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093893) (lf 3375445) (lf 6789194540624220913696) (lf 112710479093893)) (node (lf 10920940896786848186376) (lf 8486421102795223040044) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 99135754527523827993837576) (lf 8412724221582542372950) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 855758701897170952) (lf 1908841) (lf 1908841))) (node (node (lf 10182836931262867980292) (lf 837755296490422283) (lf 8560199067492894195748) (lf 10182836931262867980292)) (node (lf 97318457409680) (lf 8634112153373526245428) (lf 97318457409680) (lf 97318457409680)) (node (lf 130856783569098) (lf 1130507969470382092) (lf 130856783569098) (lf 130856783569098)) (node (lf 132507192058063) (lf 738667310071709708) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1286173) (lf 131950455947328) (lf 999895880608301104) (lf 1286173)) (node (lf 3825655861) (lf 963872580610555962) (lf 3825655861) (lf 3825655861)) (node (lf 12691792317210438565960) (lf 1130534359360454692) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1810621) (lf 7231862348601457147924) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1597603) (lf 3391797) (lf 1044917583901933590) (lf 1597603)) (node (lf 55528894341157) (lf 8486421093999130017820) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 7822338331533634011208) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 6051225685288554807304) (lf 15369789635) (lf 15369789635))) (node (node (lf 1187975) (lf 3539291) (lf 882793493800976416) (lf 1187975)) (node (lf 1351106279510409228) (lf 1053936879261270060) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 1026940570264436826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 1044909887320621064) (lf 16175145189) (lf 16175145189))) (node (node (lf 10256777031044682629126) (lf 1053936877918584843) (lf 8560081975002093977638) (lf 10256777031044682629126)) (node (lf 12282388627) (lf 837769594705231926) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 1130525562193559572) (lf 14430150867) (lf 14430150867)) (node (lf 132507192074417) (lf 7010591487311040937996) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506840682637) (lf 1080980467862077524) (lf 882806687940509752) (lf 121506840682637)) (node (lf 12685107355) (lf 963872583295090746) (lf 12685107355) (lf 12685107355)) (node (lf 121510733373595) (lf 138000521101360) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 792714903646765076) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 747682205907861530) (lf 11074117765)) (node (lf 6912663591) (lf 8855473069064303984668) (lf 6912663591) (lf 6912663591)) (node (lf 8412670170696942895236) (lf 1008916276150272072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 7453223270889304653832) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 2214731785) (lf 3408231) (lf 747687704002871332) (lf 2214731785)) (node (lf 103915728511117) (lf 963869282075672628) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 1035953267077333092) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 666609716033650700) (lf 16040943819) (lf 16040943819))) (node (node (lf 12416458903) (lf 900819990092513334) (lf 8781505954281794551846) (lf 12416458903)) (node (lf 828761849185206420) (lf 8412634131997808754742) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1531272257522515988) (lf 1130493676758532122) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056403) (lf 999876089399001100) (lf 2056403) (lf 2056403))) (node (node (lf 6375596059) (lf 1053965465221333003) (lf 1071957873766629432) (lf 6375596059)) (node (lf 69823350956091) (lf 1008916274136809536) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1130534361105285182) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 999880487445512212) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9731907717) (lf 3342663) (lf 999883785980543002) (lf 9731907717)) (node (lf 7046897703) (lf 819749698637578284) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852103) (lf 1053954471447314508) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 792708305905909768) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1812127763) (lf 3408241) (lf 8781478931584518651940) (lf 1812127763)) (node (lf 1433767) (lf 954862085505450036) (lf 1433767) (lf 1433767)) (node (lf 8707854107422429315212) (lf 1130507969201946632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 8559982881516640485388) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50031738740763) (lf 109960223064128) (lf 7231952435987167510576) (lf 50031738740763)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106488855) (lf 1130504672277626912) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 7010456383720266088468) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342749213) (lf 8412490002516081475612) (lf 1044942872669454404) (lf 35736342749213)) (node (lf 105015575691422) (lf 1035944469373550656) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025162959) (lf 138004682096728) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 738672807629848598) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548883) (lf 3408169) (lf 8191183113528157863958) (lf 548883)) (node (lf 12013838499) (lf 963856087936139292) (lf 12013838499) (lf 12013838499)) (node (lf 1017928978064244931) (lf 1080987063388209216) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101313244) (lf 666607517010395144) (lf 15101313244) (lf 15101313244))) (node (node (lf 918828891648401540) (lf 3490133) (lf 7010591498306157215776) (lf 918828891648401540)) (node (lf 12550774947) (lf 8412679162496524402732) (lf 12550774947) (lf 12550774947)) (node (lf 127556839309448) (lf 1008923972731666518) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584161895) (lf 882780299124572168) (lf 7584161895) (lf 7584161895))) (node (node (lf 14295408787) (lf 963856091224653852) (lf 1044925280483409956) (lf 14295408787)) (node (lf 131953275027600) (lf 1080962875072053300) (lf 131953275027600) (lf 131953275027600)) (node (lf 62127843418185) (lf 1130525561656688652) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855513644349823500462) (lf 6789149493632830849036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888187405) (lf 1008916274136809483) (lf 999895880608448560) (lf 18143888187405)) (node (lf 12416639157) (lf 1035930175722225722) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346960968) (lf 1130511269750145062) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 69826438225983) (lf 8191093040436098662420) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 6125039693076896153626) (lf 2483101701)) (node (lf 99517413499013) (lf 8855401011470265925660) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 8633995070778330677320) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 693629114103578632) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3277151) (lf 87966836457504) (lf 1302663)) (node (lf 11879686309) (lf 8043600170231632674868) (lf 11879686309) (lf 11879686309)) (node (lf 129206375243971) (lf 8855491117547673960538) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080992019110461640) (lf 1071931485487562760) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671546515) (lf 837768490630152203) (lf 828753595599355942) (lf 10671546515)) (node (lf 1482805) (lf 963870381587300406) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1130493676490096662) (lf 14698602707) (lf 14698602707)) (node (lf 132507124990128) (lf 828739302619283468) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 8117288054694580748428) (lf 981902375571374166) (lf 101160975908920) (lf 8117288054694580748428)) (node (lf 12550824091) (lf 1008908579568877626) (lf 12550824091) (lf 12550824091)) (node (lf 9224371956933029675210) (lf 138001057890360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3318163) (lf 8560117993903508357140) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 7010591495007622332442) (lf 13221798021)) (node (lf 1035923583015338118) (lf 6715425585324827770924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 47834058006599) (lf 1053952272424058952) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307497435301) (lf 6494001586253917896712) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5436088337) (lf 3309929) (lf 7010555471708161441828) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 1035926877187342388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920104516) (lf 1053968765098475622) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726117) (lf 8781316788803793485836) (lf 15906726117) (lf 15906726117))) (node (node (lf 12416360585) (lf 1026920777309929483) (lf 8781532975879558823974) (lf 12416360585)) (node (lf 34638441930803) (lf 918834387998048310) (lf 34638441930803) (lf 34638441930803)) (node (lf 117112149942421) (lf 1130507970409906202) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 76971720179724) (lf 1728691) (lf 1728691))) (node (node (lf 10805829787) (lf 1053967664244621323) (lf 882809986475393086) (lf 10805829787)) (node (lf 69823216705591) (lf 1080973869248479296) (lf 69823216705591) (lf 69823216705591)) (node (lf 1826911) (lf 16845045830) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 1044916484390387732) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106507) (lf 3244363) (lf 6789140497428692369440) (lf 106507)) (node (lf 7046832165) (lf 918828887084367916) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 963886876946251860) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777123) (lf 8560081958509419560968) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 14161191059) (lf 3424627) (lf 882795691616272420) (lf 14161191059)) (node (lf 16040452263) (lf 8265123228703135580212) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 137997836746760) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 7010483400919983849484) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 120407194837147) (lf 117656804573248) (lf 8191183127821809025072) (lf 120407194837147)) (node (lf 100617327796375) (lf 8634103147273783115830) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631447) (lf 137999447359520) (lf 122609976631447) (lf 122609976631447)) (node (lf 2015464) (lf 693635712381304852) (lf 2015464) (lf 2015464))) (node (node (lf 10625756967207516225564) (lf 8264952078723155656732) (lf 999910174259494982) (lf 10625756967207516225564)) (node (lf 4362592313) (lf 981902372551442496) (lf 4362592313) (lf 4362592313)) (node (lf 1008928926708973774) (lf 5460866824533992112136) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 7010510428015306260502) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 855766397270605846) (lf 1204357)) (node (lf 15235080355) (lf 1035913683047809052) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 1080989262411497536) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101296800) (lf 6051207670890045292552) (lf 15101296800) (lf 15101296800))) (node (node (lf 385041) (lf 3178841) (lf 8560118000500578123808) (lf 385041)) (node (lf 15772115107) (lf 8412724198492798189612) (lf 15772115107) (lf 15772115107)) (node (lf 1663051) (lf 1053959969005453398) (lf 1663051) (lf 1663051)) (node (lf 7584161865) (lf 74772159971336) (lf 7584161865) (lf 7584161865))) (node (node (lf 14295474325) (lf 1080949679992307723) (lf 8560289139485441769508) (lf 14295474325)) (node (lf 3959857203) (lf 7822257256844736544822) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298487312) (lf 1130491477332590612) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1974385) (lf 747674509863337996) (lf 1974385) (lf 1974385))) (node (node (lf 1279039888305586188) (lf 1026932871938015243) (lf 855785088968278072) (lf 1279039888305586188)) (node (lf 172627486793778) (lf 900822188511789114) (lf 172627486793778) (lf 172627486793778)) (node (lf 1558297154224275482) (lf 137999850078246) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1040449) (lf 6789149498030877360148) (lf 1040449) (lf 1040449)))) (node (node (node (lf 4630618117) (lf 3473719) (lf 720660608143589402) (lf 4630618117)) (node (lf 810742502000967812) (lf 981870489130188828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907571875973) (lf 954873080621727816) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 720650712538939400) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 3309923) (lf 1071944679627096096) (lf 1695903)) (node (lf 12684992677) (lf 8855256909476329340980) (lf 12684992677) (lf 12684992677)) (node (lf 129207314768067) (lf 8634103170363527299168) (lf 129207314768067) (lf 129207314768067)) (node (lf 199018987479138) (lf 6051198665889813790732) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 14429708439) (lf 1026919677798285323) (lf 8191183122324250886182) (lf 14429708439)) (node (lf 1387137825643986964) (lf 1035927976698970166) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 1130507970141470742) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 855760899712466956) (lf 811059) (lf 811059))) (node (node (lf 8117414157133615890572) (lf 1053959967663112203) (lf 909828285167910968) (lf 8117414157133615890572)) (node (lf 12685107357) (lf 1035930177333149754) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956382669815962) (lf 1130525564609478712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 855765298966937620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3227973) (lf 855768596293861402) (lf 319495)) (node (lf 3288653861) (lf 8264952087519248678956) (lf 3288653861) (lf 3288653861)) (node (lf 98531217785703672605851654) (lf 8634058123372137234508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 747672309632122888) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 11879456909) (lf 3457387) (lf 792723700276658212) (lf 11879456909)) (node (lf 7449485359) (lf 7527172400960118521908) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1130484879457419272) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 6051225687487578062860) (lf 16175177933) (lf 16175177933))) (node (node (lf 101165808402580) (lf 100064618856502) (lf 91265371340838) (lf 101165808402580)) (node (lf 31339772698647) (lf 954863185017077814) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112082825364) (lf 137999044706330) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800663) (lf 6051207677487115059220) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671579287) (lf 1080990363466727526) (lf 104459510874174) (lf 10671579287)) (node (lf 69823216672799) (lf 1035940071326974016) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690001951) (lf 138002265997386) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195157) (lf 720658409120333846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 42334217805837) (lf 3490125) (lf 738678305187987488) (lf 42334217805837)) (node (lf 3825606665) (lf 1008900880973955116) (lf 3825606665) (lf 3825606665)) (node (lf 44535120437257) (lf 8855446078252865290324) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288167) (lf 828737102924939272) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 12013756563) (lf 3449251) (lf 8191237164420267802660) (lf 12013756563)) (node (lf 4362477615) (lf 8486511179185817124916) (lf 4362477615) (lf 4362477615)) (node (lf 6375989323) (lf 1130534357481406472) (lf 6375989323) (lf 6375989323)) (node (lf 69826438291535) (lf 720652912099065868) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 102815008776339) (lf 123154362794048) (lf 855780690921766960) (lf 102815008776339)) (node (lf 7010591510958326464662) (lf 8855473083357955145782) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 1130494776941264932) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 7010483405318030360596) (lf 2056427) (lf 2056427))) (node (node (lf 10805829789) (lf 6863008536317934354460) (lf 127550328799302) (lf 10805829789)) (node (lf 35737953509409) (lf 1053959967663112256) (lf 35737953509409) (lf 35737953509409)) (node (lf 1008928926440472734) (lf 6124949611188743929864) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473693) (lf 8191102048734865047574) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 792716003158392854) (lf 155653)) (node (lf 15100813457) (lf 819740902544556060) (lf 999910174259544138) (lf 15100813457)) (node (lf 5033746499) (lf 1035947767908483136) (lf 5033746499) (lf 5033746499)) (node (lf 6510338129) (lf 5682263782215928414216) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000834017453136196747268) (lf 3260753) (lf 747685503771656224) (lf 81000834017453136196747268)) (node (lf 10920940896786848202788) (lf 94566456229932) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933703852041) (lf 1080980467258097748) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108013067185963174) (lf 7231979435594699227144) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 29139004465157) (lf 3408255) (lf 999889283538534436) (lf 29139004465157)) (node (lf 91882494649641645491191824) (lf 8634103146174271488052) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 1130493675819008012) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 7231862344203410636812) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 981886983952629915) (lf 126450682822667) (lf 882802289893998640) (lf 981886983952629915)) (node (lf 9076653868811560468630) (lf 900822184887844922) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 137999715794980) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056381) (lf 8560009907512451268628) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1597575) (lf 3309873) (lf 882787995705966614) (lf 1597575)) (node (lf 3557138469) (lf 8633977032190565351452) (lf 3557138469) (lf 3557138469)) (node (lf 97926681079912863791333380) (lf 1080992560946430016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106993846205060452603936802) (lf 675614716265152520) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 647199) (lf 3440987) (lf 8191210140623480274976) (lf 647199)) (node (lf 128655344124066) (lf 1026915281496997932) (lf 128655344124066) (lf 128655344124066)) (node (lf 58829979607107) (lf 8855446081551400173658) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175145191) (lf 909801897425715208) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230220957683957892) (lf 918828887084204043) (lf 7453277330577507614758) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8486340043499488362550) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1130514567077117972) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 7453277316283856453644) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572230805) (lf 981901276059746388) (lf 882806686732550200) (lf 121506572230805)) (node (lf 105016045559963) (lf 8265096210403906191418) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 1130507971886301232) (lf 122610379350171) (lf 122610379350171)) (node (lf 3187075) (lf 8781397857995132813332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 7453223280784909303834) (lf 11074084997)) (node (lf 1026919682631049348) (lf 1008892086894460956) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670172896167502018) (lf 8412724213885960978504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603336999258325028) (lf 7010501413119470108680) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3506533) (lf 747687702794911780) (lf 2214731789)) (node (lf 103915728511141) (lf 900818886352961588) (lf 103915728511141) (lf 103915728511141)) (node (lf 1053962173263995074) (lf 1080987064327864416) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 15906726091) (lf 7231790286609372577804) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659209) (lf 100059853537287) (lf 855775194571587622) (lf 10134659209)) (node (lf 103915996881045) (lf 900819989488533558) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734814781461) (lf 1130525562327777302) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 882782498684698636) (lf 2023635) (lf 2023635))) (node (node (lf 6375612447) (lf 1080983764853276683) (lf 1071957873766563896) (lf 6375612447)) (node (lf 1564735) (lf 954873077803057216) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 138001460691006) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 882786896731209748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3227975) (lf 84668301492250) (lf 1122313)) (node (lf 3288653833) (lf 8264961094718503436332) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 8634103159368411021388) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 6789194527430081380360) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1204243) (lf 3285391) (lf 828752496758816804) (lf 1204243)) (node (lf 11879702695) (lf 8633995059783214399540) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1130494775062216712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855504637150434525356) (lf 7453178237092054122508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 50029859676187) (lf 963872583899070522) (lf 1044926379995103270) (lf 50029859676187)) (node (lf 105015777091763) (lf 8265123229802647207990) (lf 105015777091763) (lf 105015777091763)) (node (lf 48934106587159) (lf 1130493677161185312) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023655) (lf 8191029990041315360788) (lf 2023655) (lf 2023655))) (node (node (lf 14966841503) (lf 6641602571436743295004) (lf 1044942872669372484) (lf 14966841503)) (node (lf 105015844192430) (lf 981901273039798336) (lf 105015844192430) (lf 105015844192430)) (node (lf 105785658228184424395685918) (lf 138004279394384) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211543) (lf 7010501420816051503126) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 7010591492808599076886) (lf 286731)) (node (lf 10699552943005363372067) (lf 900805692213428252) (lf 130849266401360) (lf 10699552943005363372067)) (node (lf 15235326147) (lf 1026943867054456896) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 6493920521460625080328) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552966797) (lf 3391829) (lf 792721500045443104) (lf 112711552966797)) (node (lf 11745468579) (lf 8633995055385167888428) (lf 11745468579) (lf 11745468579)) (node (lf 128106595131529) (lf 8486511197877514797142) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243941) (lf 8191210127429340741640) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182981046450943836164) (lf 85766202163207) (lf 8781559996377811468324) (lf 10182981046450943836164)) (node (lf 131953275027628) (lf 8855473082258443518004) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535523156041) (lf 137998105100300) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407411994831) (lf 738667310608580620) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888236565) (lf 131948912050187) (lf 1044931877553094704) (lf 18143888236565)) (node (lf 4362543159) (lf 981886979388473402) (lf 4362543159) (lf 4362543159)) (node (lf 1549291054346977364) (lf 1130500274633703462) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 137454792966332) (lf 738671707447132180) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 873787397950718084) (lf 3424565) (lf 82469278318614) (lf 873787397950718084)) (node (lf 99517413499043) (lf 918820094346887196) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 8043699260418551283784) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 6125012661583527231496) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302673) (lf 3162463) (lf 8191237162221244547104) (lf 1302673)) (node (lf 164929965760524) (lf 1080958477025542188) (lf 164929965760524) (lf 164929965760524)) (node (lf 120410416455883) (lf 8634112174264247173210) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789388489) (lf 1071931485487497224) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777044238822162438) (lf 1080958476085461003) (lf 8781442903887011250214) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 900819985864589366) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1130534358286712852) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856689) (lf 7231952416195958210572) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 103914386137229) (lf 1080980466318344203) (lf 8560172056890246201400) (lf 103914386137229)) (node (lf 12819325107) (lf 8265123232001670463546) (lf 12819325107) (lf 12819325107)) (node (lf 122610245066955) (lf 1130525564072607792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 792714904183635988) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 747682206444732442) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1035913684658733084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 8634103157169387765832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 738665111048454152) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288473609) (lf 3424615) (lf 8191102056431446442020) (lf 3288473609)) (node (lf 130304007577741) (lf 981883680853590068) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388921869) (lf 8855491123045232099428) (lf 44535388921869) (lf 44535388921869)) (node (lf 15772442827) (lf 666609716570521612) (lf 15772442827) (lf 15772442827))) (node (node (lf 12416376969) (lf 954863182198259723) (lf 882796791127900198) (lf 12416376969)) (node (lf 846776247694688404) (lf 8486421108292781178934) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1531270608053633044) (lf 1130494776270176282) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056371) (lf 8191264172823892541452) (lf 2056371) (lf 2056371))) (node (node (lf 4228112407) (lf 1080987063388209163) (lf 8560289150480558047288) (lf 4228112407)) (node (lf 35738356211759) (lf 1026930672914726976) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832803997) (lf 1130534361507938372) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 909808493958610964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490004101) (lf 3457353) (lf 8781650062872800903194) (lf 13490004101)) (node (lf 7046750217) (lf 837764092986343468) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 1080976069211586636) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 7453277314084833198088) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10134659219) (lf 3482023) (lf 7453340379872779288612) (lf 10134659219)) (node (lf 1564847) (lf 8265105214304626065460) (lf 1564847) (lf 1564847)) (node (lf 1062970472097415308) (lf 1130511267736879112) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826572574823) (lf 8781343810401557757964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 85231410240267290920763402) (lf 112155286831115) (lf 828759093157494832) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 1130507970812559392) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 7231817312605183361044) (lf 16577781943) (lf 16577781943))) (node (node (lf 53330676293661) (lf 8486276978811053899804) (lf 999906875724726340) (lf 53330676293661)) (node (lf 860289795624386718) (lf 1053958868151468096) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1130531064717836382) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 738672808166719510) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548899) (lf 3457321) (lf 8560117995003019984918) (lf 548899)) (node (lf 15235063971) (lf 981870486714056732) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 123153758814272) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 666607517547266056) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 918828892453732493) (lf 3539285) (lf 828750297064472608) (lf 918828892453732493)) (node (lf 15772000419) (lf 8855401020266358947884) (lf 15772000419) (lf 15772000419)) (node (lf 127556839309448) (lf 8855464093750886432854) (lf 127556839309448) (lf 127556839309448)) (node (lf 7047274569) (lf 882780299661443080) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339626131) (lf 1026906483658555403) (lf 999889283538681892) (lf 99516339626131)) (node (lf 131953275011216) (lf 837769590544482358) (lf 131953275011216) (lf 131953275011216)) (node (lf 62128917192777) (lf 1130534357749841932) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913600174) (lf 7010510422517748121612) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1279039888305635348) (lf 1035937874518523976) (lf 1044931877553242160) (lf 1279039888305635348)) (node (lf 1515703) (lf 1053944574500143162) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 137999849930790) (lf 1794139) (lf 1794139)) (node (lf 14093884494345342271550) (lf 8560027921910960783380) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 7010483408616565243930) (lf 4630585349)) (node (lf 125906229502117) (lf 963856090620674076) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 918844283602698312) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772442819) (lf 693629114774667272) (lf 15772442819) (lf 15772442819))) (node (node (lf 1433735) (lf 3318163) (lf 1044923081460154400) (lf 1433735)) (node (lf 12685025453) (lf 8264961099116549947444) (lf 12685025453) (lf 12685025453)) (node (lf 129207314784459) (lf 1053962168028708954) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 5534689831825006821388) (lf 1925227) (lf 1925227))) (node (node (lf 12282159251) (lf 98965106720820) (lf 7453313359374526644262) (lf 12282159251)) (node (lf 1387139475112869924) (lf 981884780365217846) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 132507124957360) (lf 828739303156154380) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 8117414157133615939732) (lf 1008923970718318603) (lf 999900278654812216) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 1026922978078392378) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1130514569493037112) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 7231979442191768993812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3547567) (lf 828746999200677914) (lf 1105927)) (node (lf 1035927981061849222) (lf 810742495222071340) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687899719) (lf 1080973870188331080) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062977070778040516) (lf 6789149491433807593480) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 5436219409) (lf 3359083) (lf 792723699068698660) (lf 5436219409)) (node (lf 1433647) (lf 1053941275965259828) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 1080990362862747750) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 675616914617319436) (lf 15906726093) (lf 15906726093))) (node (node (lf 12416458889) (lf 1035927978913873974) (lf 91264834388006) (lf 12416458889)) (node (lf 34638441930791) (lf 8265096208204882935862) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 1130511268944838682) (lf 121510330671253) (lf 121510330671253)) (node (lf 1126035161941164210) (lf 999876089399083020) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10805829783) (lf 1080989263955099748) (lf 104458973921342) (lf 10805829783)) (node (lf 69823216705583) (lf 109959619084352) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034775) (lf 138003608223814) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 1071938082557263892) (lf 3293455) (lf 3293455)))) (node (node (node (lf 221195) (lf 3342667) (lf 7010501426313609642016) (lf 221195)) (node (lf 3825508361) (lf 954857684640202796) (lf 3825508361) (lf 3825508361)) (node (lf 57729259986953) (lf 8265123246295321624660) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608643239) (lf 8781442887394336833544) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10403111059) (lf 3506547) (lf 7453367401470543560740) (lf 10403111059)) (node (lf 16040583343) (lf 8412697181293080428596) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 137997836812296) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 7231844329804901122060) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 102814874558611) (lf 117653516058635) (lf 8560118009296671146032) (lf 102814874558611)) (node (lf 105015642742935) (lf 8855464076158700388406) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1130525562998865952) (lf 135804653068439) (lf 135804653068439)) (node (lf 2015416) (lf 8559982885914686996500) (lf 2015416) (lf 2015416))) (node (node (lf 87046201075363972919820304) (lf 8412526031313100505116) (lf 1071967769371164742) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 1008923970718318656) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 5682227753418909384712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326235) (lf 747680006213517334) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1335429) (lf 3506477) (lf 855766398478565398) (lf 1335429)) (node (lf 1466531) (lf 1053928081825726492) (lf 1466531) (lf 1466531)) (node (lf 55531042054213) (lf 125352782102592) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 6124994647185017716744) (lf 1859683) (lf 1859683))) (node (node (lf 647185) (lf 3227993) (lf 7231979448788838760480) (lf 647185)) (node (lf 102266259734690) (lf 8486511174787770613804) (lf 102266259734690) (lf 102266259734690)) (node (lf 50032947060803) (lf 1080981566769725526) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282160193960349040712) (lf 74772696842248) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12147925125) (lf 85770362912779) (lf 8781695104366632828964) (lf 12147925125)) (node (lf 3959873587) (lf 7896044233139708969014) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298454544) (lf 1130493676355878932) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856913489) (lf 8191102043237306908684) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 88521223397525) (lf 1053954470104891403) (lf 855785089639366712) (lf 88521223397525)) (node (lf 1414164371814629402) (lf 8043699252721969889338) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 1130525563401519142) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 925793) (lf 747678906701889556) (lf 925793) (lf 925793)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 720660608680460314) (lf 2483200005)) (node (lf 1026919682631049378) (lf 8412724189696705167388) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377247941) (lf 8265105225299742343240) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 720650713075810312) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695919) (lf 3375461) (lf 8560289137286418513952) (lf 1695919)) (node (lf 11611185293) (lf 819754096684089396) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478226456770) (lf 8855464099248444571744) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 199018987479114) (lf 6124985642184786214924) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 14429905047) (lf 1053941275965161483) (lf 8560118003799113007142) (lf 14429905047)) (node (lf 1387139475112755220) (lf 1053942375476887606) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 8043744303020015894674) (lf 137998776188950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 7453340366678639755276) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 1080981567373705302) (lf 8560199078488010473528) (lf 1302559)) (node (lf 12685058221) (lf 8855491099955487916090) (lf 12685058221) (lf 12685058221)) (node (lf 15101305051) (lf 1130534360702631992) (lf 15101305051) (lf 15101305051)) (node (lf 3227913) (lf 8560145015501272629268) (lf 3227913) (lf 3227913)))) (node (node (node (lf 581639) (lf 3260741) (lf 855768596964950042) (lf 581639)) (node (lf 3825524773) (lf 8855247897879028072492) (lf 3825524773) (lf 3825524773)) (node (lf 98531217821735768226848774) (lf 981896877409255500) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062977070777794724) (lf 7453232278088559411208) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 10805715081) (lf 3506539) (lf 8191147092427720228900) (lf 10805715081)) (node (lf 4228243495) (lf 8265042163909842763828) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849485) (lf 1130485978969063432) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6125012663782550487052) (lf 16175177901) (lf 16175177901))) (node (node (lf 101165137297544) (lf 100064014286859) (lf 999890383050244134) (lf 101165137297544)) (node (lf 34638307581975) (lf 8265105215404137693238) (lf 34638307581975) (lf 34638307581975)) (node (lf 990909030104334484) (lf 137999044771866) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800631) (lf 7010438369321756573716) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095707) (lf 126452293746699) (lf 999903577189777470) (lf 12819095707)) (node (lf 96111964126363120197550110) (lf 1053954470104891456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364451415) (lf 1130525565817438282) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 720658409657204758) (lf 3227925) (lf 3227925)))) (node (node (node (lf 80999653353768227677749252) (lf 3539277) (lf 738678305724858400) (lf 80999653353768227677749252)) (node (lf 7046897713) (lf 1026915279751872556) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745221) (lf 1008922873220038740) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 828737103596027912) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161240211) (lf 3187075) (lf 8560172045895129923620) (lf 14161240211)) (node (lf 62126769446959) (lf 8634085131775761973300) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731147) (lf 1130484879725854732) (lf 7449731147) (lf 7449731147)) (node (lf 69826438291503) (lf 8560009903114404757516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120409073901723) (lf 123151745286155) (lf 855780692129726512) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 1035927978309894198) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254360342678) (lf 1130500274499485732) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056411) (lf 7231844334202947633172) (lf 2056411) (lf 2056411))) (node (node (lf 123705863954589) (lf 819740898383806492) (lf 122052099637318) (lf 123705863954589)) (node (lf 4362477601) (lf 1080981565829988416) (lf 4362477601) (lf 4362477601)) (node (lf 1004422578034032798) (lf 6493884492663606050824) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490077) (lf 8781397859094644441110) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 792716003695263766) (lf 548869)) (node (lf 1008894837821505680) (lf 837755296893321244) (lf 999910174259609674) (lf 1008894837821505680)) (node (lf 6644392003) (lf 1053962166686400576) (lf 6644392003) (lf 6644392003)) (node (lf 53332689952801) (lf 5903624711100845686792) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 3293521) (lf 747685504442744864) (lf 112710479126669)) (node (lf 10920940896786177097736) (lf 900814491930394668) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 57729796874249) (lf 8634058128869695373398) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365787996326) (lf 855758700689211400) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 46732801187861) (lf 3539327) (lf 1044925280483328036) (lf 46732801187861)) (node (lf 132503030849709) (lf 8855464075059188760628) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714443) (lf 1130494775330652172) (lf 16040714443) (lf 16040714443)) (node (lf 132507192090831) (lf 738667309400621068) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 981886983818403986) (lf 128649974513675) (lf 96762392526896) (lf 981886983818403986)) (node (lf 1515577) (lf 918836583665762362) (lf 1515577) (lf 1515577)) (node (lf 53332287348809) (lf 1130525563267301412) (lf 53332287348809) (lf 53332287348809)) (node (lf 1941725) (lf 6125057704176870785044) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335443) (lf 3326257) (lf 82468741365782) (lf 1335443)) (node (lf 6778363941) (lf 900805695837372444) (lf 6778363941) (lf 6778363941)) (node (lf 112713432342723) (lf 128651317035072) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504023779) (lf 675614716802023432) (lf 15504023779) (lf 15504023779))) (node (node (lf 647215) (lf 3473755) (lf 882793492593016864) (lf 647215)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1008926171754922074) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404873) (lf 74772696924168) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 792724799251415078) (lf 1237015)) (node (lf 12550856883) (lf 8633913996089433210934) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 137998642053140) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488242360368) (lf 792710505600253964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88521223348365) (lf 1008922871206674443) (lf 7453367412465659838520) (lf 88521223348365)) (node (lf 12685107379) (lf 954865384040333370) (lf 12685107379) (lf 12685107379)) (node (lf 121510733439179) (lf 138000521019440) (lf 121510733439179) (lf 121510733439179)) (node (lf 3195139) (lf 7010555462912068419604) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3440955) (lf 6789149501329412243482) (lf 13221568645)) (node (lf 1368103) (lf 1026906485403975708) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603338648727093284) (lf 7231862342004387381256) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 3539301) (lf 7453232293481722200100) (lf 3288473613)) (node (lf 97318390243469) (lf 918833285130879028) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053962173398212802) (lf 8634112179761805312100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407411962059) (lf 666609715362562060) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12416376981) (lf 100064618348598) (lf 8191210143922015158310) (lf 12416376981)) (node (lf 846777897163571364) (lf 7896125297933001785398) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 76971183226892) (lf 2023603) (lf 2023603))) (node (node (lf 2080595991) (lf 119855223881739) (lf 999900278654959672) (lf 2080595991)) (node (lf 35738356244535) (lf 963880277192015936) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 1130525565012131902) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 81369229738004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4899086345) (lf 3260743) (lf 999883785980395546) (lf 4899086345)) (node (lf 7046832167) (lf 8412535047308448284716) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 1026932873683042380) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 7010555456314998652936) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 3309935) (lf 828752497295687716) (lf 1543675923)) (node (lf 12819243183) (lf 918833288486420532) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 1130500272620437512) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 693631313797922828) (lf 1957999) (lf 1957999))) (node (node (lf 50029725442067) (lf 1080966172666970123) (lf 1071947978161979430) (lf 50029725442067)) (node (lf 101717107957927) (lf 8486484158687564480566) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 1130494776672829472) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023639) (lf 6051225691885624573972) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843104918) (lf 6715389547731715719196) (lf 107758045757508) (lf 8191210140627843104918)) (node (lf 105015844192414) (lf 1008922871206674496) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025195735) (lf 138004682096720) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227927) (lf 7231862349700968775702) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3260711) (lf 828744800177422358) (lf 548875)) (node (lf 11208532131) (lf 918820090991345692) (lf 1044957166320730192) (lf 11208532131)) (node (lf 14161633475) (lf 1035951066443415616) (lf 14161633475) (lf 14161633475)) (node (lf 6510223393) (lf 7010429355525432049672) (lf 6510223393) (lf 6510223393))) (node (node (lf 774704907479523460) (lf 3424597) (lf 792721500716531744) (lf 774704907479523460)) (node (lf 12550791341) (lf 918828890439909420) (lf 12550791341) (lf 12550791341)) (node (lf 15570903236) (lf 8634085150467459645526) (lf 15570903236) (lf 15570903236)) (node (lf 57731273498697) (lf 8560145008904202862600) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10537312403) (lf 85766202163211) (lf 90165859713060) (lf 10537312403)) (node (lf 1080961229026328720) (lf 1035926878798266420) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192783) (lf 1130514566540247052) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317913796814) (lf 8191093036038052151308) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 18143888236557) (lf 9060728896) (lf 1071953475719970864) (lf 18143888236557)) (node (lf 4362543157) (lf 1008908577555349562) (lf 4362543157) (lf 4362543157)) (node (lf 1549287205854937160) (lf 1130504672680280102) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 8523735103) (lf 738671708118220820) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 872488965) (lf 3473717) (lf 1044917583902081046) (lf 872488965)) (node (lf 125905692565667) (lf 8265096193911231774748) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 8265060189303468556360) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772475619) (lf 6493947543058389352456) (lf 15772475619) (lf 15772475619))) (node (node (lf 1433745) (lf 3211615) (lf 87966299504672) (lf 1433745)) (node (lf 164929764360204) (lf 819754092523339828) (lf 164929764360204) (lf 164929764360204)) (node (lf 129206509478091) (lf 8855473103149164445786) (lf 129206509478091) (lf 129206509478091)) (node (lf 15638241481) (lf 999873890375893000) (lf 15638241481) (lf 15638241481))) (node (node (lf 10256777044239291965446) (lf 94566456066059) (lf 7010591501604692099110) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 918834384642506806) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990184) (lf 828739301948194828) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 121506572181645) (lf 116557293273172) (lf 909828284765225016) (lf 121506572181645)) (node (lf 105015911276699) (lf 981886981804605498) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 1130534360165761072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 8560081965106489327636) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3244351) (lf 8191102050933888303130) (lf 11074183301)) (node (lf 127005875298467) (lf 1053928083168247836) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670172896167501956) (lf 1026930674659786824) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132901) (lf 738665111585325064) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5435957257) (lf 3457383) (lf 8560036937906308562980) (lf 5435957257)) (node (lf 103915460010125) (lf 1008905279020466228) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 1053967665586847844) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234498250) (lf 8191020978444014092300) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 10805747849) (lf 963870384875814966) (lf 882796791798988838) (lf 10805747849)) (node (lf 846777897163456660) (lf 8633995060882726027318) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1531272257522401300) (lf 1130500273828397082) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 8560199054298754662412) (lf 1859795) (lf 1859795))) (node (node (lf 6375596055) (lf 123154363039840) (lf 882809985267433534) (lf 6375596055)) (node (lf 69823350956087) (lf 1035937872303685696) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832738461) (lf 138002265882694) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 81369766690836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490069641) (lf 3162443) (lf 6125057710773940551712) (lf 13490069641)) (node (lf 3825606693) (lf 837764097147093036) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453641) (lf 8265105231896812109908) (lf 44535120453641) (lf 44535120453641)) (node (lf 108203214782563847118569510) (lf 792708306576998408) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10403094675) (lf 3359091) (lf 855774095059959844) (lf 10403094675)) (node (lf 1958063) (lf 8412679166894570913844) (lf 1958063) (lf 1958063)) (node (lf 1695823) (lf 137997836664840) (lf 1695823) (lf 1695823)) (node (lf 62129856897071) (lf 6051252709085342334988) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 85232590831888008332066826) (lf 116553870213127) (lf 828759093828583472) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 8855446061760190873654) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641372183) (lf 137999447277600) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577650871) (lf 693635711173345300) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625612834976808796176) (lf 8855211860285916020764) (lf 1044942872669519940) (lf 10625612834976808796176)) (node (lf 35738356228145) (lf 1080980466318344256) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099727) (lf 1130534363252768862) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 6494001593950499291158) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522857) (lf 8781478923887937257494) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1008892084880932892) (lf 1368227) (lf 1368227)) (node (lf 42336097181763) (lf 1035953265466703936) (lf 42336097181763) (lf 42336097181763)) (node (lf 123709958095008) (lf 8559955857719852957704) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 918828892453707908) (lf 3359063) (lf 828750297735561248) (lf 918828892453707908)) (node (lf 15772115117) (lf 963864886713696300) (lf 15772115117) (lf 15772115117)) (node (lf 15570903176) (lf 1026938371241181270) (lf 15570903176) (lf 15570903176)) (node (lf 7584161893) (lf 8560172030501967134728) (lf 7584161893) (lf 7584161893))) (node (node (lf 10537312389) (lf 1053928081825431563) (lf 1044925280483475492) (lf 10537312389)) (node (lf 1466419) (lf 7379535399074901999670) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1130485979774369812) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1080995317645164718) (lf 7453232280287582666764) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1279039888305635340) (lf 109960223506504) (lf 1071953475720118320) (lf 1279039888305635340)) (node (lf 1515701) (lf 1080966172667019322) (lf 1515701) (lf 1515701)) (node (lf 52232909840411) (lf 1130514568285077542) (lf 52232909840411) (lf 52232909840411)) (node (lf 1040497) (lf 8781388850795878055956) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1409392645) (lf 3408183) (lf 7231844337501482516506) (lf 1409392645)) (node (lf 125905692565637) (lf 8265123215508996046876) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 8412670170690432434248) (lf 125908377215173) (lf 125908377215173)) (node (lf 15772442787) (lf 693629115311538184) (lf 15772442787) (lf 15772442787))) (node (node (lf 1695879) (lf 3342687) (lf 999887084515426336) (lf 1695879)) (node (lf 11879686285) (lf 8412535051706494795828) (lf 11879686285) (lf 11879686285)) (node (lf 120410416439491) (lf 1080983765792981082) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076801099) (lf 5682263784414951669772) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14429642899) (lf 98960341893131) (lf 828753596270444582) (lf 14429642899)) (node (lf 1387139475112869908) (lf 1008906378532094006) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14430134419) (lf 1130500273559961622) (lf 14430134419) (lf 14430134419)) (node (lf 132506990739632) (lf 8560117989505461846028) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 8117414157133615939724) (lf 1035945571099918422) (lf 1044936275599605816) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 8634112156672061128762) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029609626) (lf 138001057972280) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 855765297758978068) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3178821) (lf 8191183115727181119514) (lf 73735)) (node (lf 1035927981531652230) (lf 7379508371979579588652) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 56630687883331) (lf 8043744298613848326220) (lf 56630687883331) (lf 56630687883331)) (node (lf 1062977070778040484) (lf 7010510420318724866056) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9731940489) (lf 3391851) (lf 7453277329477995986980) (lf 9731940489)) (node (lf 3288719399) (lf 1080962874132135988) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 1080992561886003306) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 675616915288408076) (lf 15906726061) (lf 15906726061))) (node (node (lf 828750302433935496) (lf 1080963975187660854) (lf 91265371258918) (lf 828750302433935496)) (node (lf 34638441930775) (lf 8486457137089800208438) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960574963908) (lf 137999044624410) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023543) (lf 999876089399148556) (lf 2023543) (lf 2023543))) (node (node (lf 12819112095) (lf 1080989262411497483) (lf 104459510792254) (lf 12819112095)) (node (lf 69823216705567) (lf 1008918473160097856) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825498701915) (lf 138004682096710) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 999880487445659668) (lf 3326223) (lf 3326223)))) (node (node (node (lf 614411) (lf 3440973) (lf 7231862355198526914592) (lf 614411)) (node (lf 7046897701) (lf 963864884029161516) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852101) (lf 981901275455766612) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726957799) (lf 7010591485112017682440) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013723795) (lf 3539315) (lf 882795692287361060) (lf 12013723795)) (node (lf 1450033) (lf 981883683269722164) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1130525561388253192) (lf 7449747535) (lf 7449747535)) (node (lf 61030076833839) (lf 720652910891106316) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 120407060603027) (lf 119852807749643) (lf 8781478938181588418608) (lf 120407060603027)) (node (lf 135802505322663) (lf 1026920779055136822) (lf 135802505322663) (lf 135802505322663)) (node (lf 135254830145746) (lf 1130531060557086752) (lf 135254830145746) (lf 135254830145746)) (node (lf 16510681272) (lf 6051252713483388846100) (lf 16510681272) (lf 16510681272))) (node (node (lf 10625756967207516225552) (lf 8855247889082935050268) (lf 5906235462) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 1026938369496236096) (lf 4362592305) (lf 4362592305)) (node (lf 1008928926708973726) (lf 5903588682303826657288) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375389) (lf 747680006884605974) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3522861) (lf 8191210135125922136086) (lf 1597573)) (node (lf 1859747) (lf 1080949679992602652) (lf 1859747) (lf 1859747)) (node (lf 55531042086981) (lf 1053968763756265536) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 6493929528659879837704) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3277145) (lf 855771894828744736) (lf 385035)) (node (lf 128654538801314) (lf 8855446056262632734764) (lf 128654538801314) (lf 128654538801314)) (node (lf 58829040083011) (lf 8412724223781565628506) (lf 58829040083011) (lf 58829040083011)) (node (lf 132506789404901) (lf 999873890375745544) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14295408773) (lf 810742494416699403) (lf 6789194543922755797030) (lf 14295408773)) (node (lf 12282405043) (lf 8043618185729653817398) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130494775867523092) (lf 1728595) (lf 1728595)) (node (lf 7584211025) (lf 8781397853597086302220) (lf 7584211025) (lf 7584211025))) (node (node (lf 88521223397517) (lf 1080976068271767563) (lf 855785090176237624) (lf 88521223397517)) (node (lf 172627486793754) (lf 8486421110491804434490) (lf 172627486793754) (lf 172627486793754)) (node (lf 1558295504352788506) (lf 1130531060959739942) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 925761) (lf 747678907372978196) (lf 925761) (lf 925761)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 8560009910810986151962) (lf 4630683653)) (node (lf 1026915284114751620) (lf 8486511165991677591580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747289221) (lf 963880279876485192) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 6125057697579801018376) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 927837191354318982) (lf 3391845) (lf 6494001601647080685604) (lf 927837191354318982)) (node (lf 15906218149) (lf 837768491032854580) (lf 15906218149) (lf 15906218149)) (node (lf 981897982156300482) (lf 1026943868799320160) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 199018786078794) (lf 6493920523659648335884) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 100615985488019) (lf 1080962875676033076) (lf 8781478932684030279718) (lf 100615985488019)) (node (lf 101716973740197) (lf 1080963973643763766) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1130514567211335702) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 855760900383555596) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214846491) (lf 117656200593419) (lf 101160975990840) (lf 2214846491)) (node (lf 12685058205) (lf 1053944575842664506) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 138001460543550) (lf 14832853205) (lf 14832853205)) (node (lf 3260681) (lf 882786895523250196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122439) (lf 3342661) (lf 855768597501820954) (lf 1122439)) (node (lf 2617548809) (lf 810742499382820908) (lf 2617548809) (lf 2617548809)) (node (lf 98531217821735768159698950) (lf 8486511192379956658252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 747672310303211528) (lf 1892455) (lf 1892455))) (node (node (lf 11879456905) (lf 3539307) (lf 8560081973902582349860) (lf 11879456905)) (node (lf 7449468967) (lf 8412616116499787612212) (lf 7449468967) (lf 7449468967)) (node (lf 121509793800333) (lf 1130488177992351752) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 7010456379322219577356) (lf 15906676941) (lf 15906676941))) (node (node (lf 101165808402568) (lf 102263641604154) (lf 1044926379995037734) (lf 101165808402568)) (node (lf 93696104730989123407855654) (lf 8412679167994082541622) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960574849172) (lf 1130525562596212762) (lf 120960574849172) (lf 120960574849172)) (node (lf 7986798679) (lf 675621312663830548) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966579355) (lf 1080992560946429963) (lf 999903577189843006) (lf 14966579355)) (node (lf 96114251527134608588390430) (lf 1080976068271767616) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664186958) (lf 1130531063375659082) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 81000833945388945089052676) (lf 3178833) (lf 8191093047033168429088) (lf 81000833945388945089052676)) (node (lf 7046832137) (lf 1035922479140831276) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 1026937271729553492) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805726941351) (lf 828737104132898824) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8781532974780047196196) (lf 7748434236364146507923)) (node (lf 4362477613) (lf 8855446060660679245876) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1130485979237498892) (lf 6375989319) (lf 6375989319)) (node (lf 110620845065368920025317422) (lf 6125057699778824273932) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 120409073868947) (lf 125353386082368) (lf 8560145030894435418160) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 8855491097756464660534) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830145686) (lf 1130507971080994852) (lf 135254830145686) (lf 135254830145686)) (node (lf 2056379) (lf 720657308937617428) (lf 2056379) (lf 2056379))) (node (node (lf 15100813471) (lf 7527091322972686172188) (lf 127550328864838) (lf 15100813471)) (node (lf 1597507) (lf 117656200593472) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 630578719320277000) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 6789194535126662774806) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p41048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e529cbc1dd07d94e5615182a1004e02e495d539383a64b7a969c1db25a54e3e3be877f271d4e463be877f005e00c46858d23271f03bc0d18186a71b0c741e9839ca60f036498347db8fb623fc3dd538b9a9a098c6a845f78bee337a6ddcdbb04c636729c4c405002d4e1e27f8d94a70b09c46bd534181ae4d029c1c0ad259534669c18d1919fa06346804d198326063c68c53839a3635240c88d02a7031dfc1ca83e4a6ff35c40e08d3ea6fb0c6c9ad537b825203ac0738d18a6f3016c3e9880f01521bec126537781a235ca9bac50126e713dc6e8537191f220329b7c0cd018e33629b6c25b04ca338a9b5c8050f7b23e43de536381a24d8c6b35369831607ba9b3c4f71b314d9602c80a9261604c29b1c0cd26c30554672535f8efa15842b785fd1b394d7606a80a8a6b70cd494c839ca6b3240c421535781760fb29aac0d1019a3382415c82b06694d4e6cb86671b9d4d4647f87c4a69f35343338d56a69b190496ac73f25aa22f29a5c6ed0dd232d29a4c04b011d4d1e3758cb0a68b06fc0c780a900fe4d0e3e688fd0f854d06020808e976f1dfc3bd8bbb0dd62eda99fc77f0efa32bc5dc816914954cf63c287832677010402181b8a67313f42808dcea66f21ac3dac0a90f6a1f5a99ac7d101514cce20093318152116c3e8932f91f22192996c05b00ba3652995c5050bf94ca610482a4a64f369c992c6672647101422f5321880a15bc22f531f804e0a9298ec77f25fd4c6e96f8d68a63314046d34245a5f6091298bc0590f5d4c562b78d56904b035427b88248f671ecc0545309a61213dc679531380b204a2988d30b01511ebe3d780a8a61f23e43f3530d8ef630a461286f318414c2e3f388f90fa11ebe3d787d2a6130b6c9848cf3104b02a439187b38faa0c143d98824a61303540668cf2a60f069c965530591fa1f8a966c0a9259a1ee2980c2f100c60da41284df185e237c23f9c8e50fe537c63bf877b1be148c63bf877b0f4a0bc46f8c217054937360ee83e898df08a464547a5a602362c3d292f90f061d2c3a08da104be097412d826119f636f46d78df100be010403892ef091a05340a98d791b9a375c2be8deb0aae351c6968de7246215ac306854718dd4c0e17683e88f5f1ebc3f48128a6031e9415e8244a5ff0d441f252fd838e04a296fc19f25c54b4647f87ee8f4b345412292fb25de35e406292d105ce01cc153877f0efa1dec15982a51b16009c015803925be358c0c7807d0f861e943f683e9017607940f084c71bde351c6f080eb0b2e05ba97dc7850f021dfc3bd82d305da4bd297cc77f257d4bde16992f584220a92979cde1247313c46f347ab89921df426d8dd71b9a379c02e84f30802118c3d58def0a0a17e42fe85ff0ac248e2978c8fd10c11eae279805d039602a43e687d10f4a1eac43f88650a2e175422c52ef83ae4bb63bf92eb85ce0fa2974c7a525cf20040f852e581524b3440052e38efe1df40c252e18efe075c1f452df83ba4aea96ec7e911ca203a96dc7e311fa1ee296cc80325af23fc3ed483f81521f343d2883f07214b5648188ee848b1dfc3bd824490231ecc40848d79202235a969c77f0efa4b3a122c2ed054108f611e801d04894b460de877f0efa06fc0e08d631a8e4b3e07a8188a59b23f43e652cb8092023a964c4ff1bad4b1e3bf92c5815a02bc1f652c380c60bc4960c20f04a14afe05680af07d14af600f802b04754aee3bf877d03110f9e3bf83e587ce02e41f252b9886620f62e585568f6f1edc41e5299a532210a95bc21904361d5295ac6a90ee54ace0b48194a56304040ac52af920220aa2b8c75f08aa15c2956c0bd0bf54aae10a802ca5530c0c55152a7809608fa952c3bb02324a8a41ac90310694a8e19092a1872e0d2294fc6b10e5d4a76295929b8b9a046c2ac5299920620a294bc5230a954a5618c824b06bd23ce479873e911f23ec44748a39146240c3fb52938f121cca948c59b073a4a3e45488b910954a36445928b9206228a944c6a50ee54a1e070830aa50b1ac43b95283840a186a44bc5711116240c44b52818efe0ed4196829ea4ff29f43cd8aa4a4fb1fe4416c8fb105949ee176829ca4f30bac14f52778b961b7c21e84e2a4eb1b542e084b509c549ce32a87870aad49c63ae83cf06bd49be2c2926d8a421522935c01b0052111a934c3b50422499e176829ea4cb4994753846d1d3949969308eab08e23a6a931c0ad016217e2930c48308d63a82000c007000a0004279846b0ad61164095925f90ce497647287e8a4b70edc1908346a4b307642fc5257816e00b210ac213042a1d5292ac505098d494e3b385f2a4a31cbc39b82e9249f142405f4fd781e614f27e5c5c709d13d967eb8f650ad63f2a926c7650eed492e278851aa49300a4205840d024a0d043aa48ad91fa22b2923c5c709d9491654283b91731490e05c8206a4831dec3bf8bbea47f017c06f8070a47b017c2468070a4770384189523988b248de28b923590c248ce47e887e8aff0ba438b45798afe1d142bc52318f06186a2fbccf10b2e33da2f9c5f7017617ca917c239046200b2916c6e30e9648ae2e7922987821e32913c5cf0f19489617782a0917f240445f52238b8e1e32910c4a10b3d487e07e8182a43b14bc298802ca4370c741e3839aa433085c1758258a42f175490ac5290b31484e125838d0509) (q (ReplayFast.packedGroup 6 0x36323f4c2491a9a01d41e480cb037a02e43bd877f031e07bc40388e50f920a84153802f00f9127e407835d024e127a1e4c1270efe0f241a883e50fd20d74407849fa6ce4e4c01780331a1635fc9a4849ea72709246a980eb03d2049c0f380cb037a015c3c1877d00d21ee447e87e3025615849dd53679b8611bc6df480f8f0a1e0c0f48249036e1dfc1a883e5024e09949c993f28fdf15842ff85f28fd31dfc1e4835107ca032c0f48249037a015c3c287831a9a364403a80eb078e0f3c3f4818b036a05b408d87f10fde2e9c6cd88f911fe1f9c401812b0b0607c23f4c1e90f061dfc50581ed0c362eca1e4c0cb049206f405680b900ae0f2437a8d4d00ea4f4c3f187e911fa23943e187d326ce02a49fe8d7b006609c46c6830b27d60a9c4078d06a7fb09246a68075019602b405c82fb1b1a4d241858d07054e4f96017880ea6cf02ec05c87490e821dec9b393871b42367438c81e51b220fd46c693e50d091bd612482650dea4f6e6a7937984be35f69ec8d4a8deb099437a825f1af91bd602b81bd27a61fa447286f49b13197c38c46f5819602b405c805704be09b41898cb50dea0b7c9ce872b27b2362265ac0b90ef61dfc994480f831e01f237ac7d300ea06f4054880f017602e43be877b0efe093432f8719273a1bd49bc8cb5177e05a4527539da7b2362a6bec0b91af90f261e487850f0607a412481b704be099405c8d7d272702e49f343c98f0a1e0c0f48249036e062c0658127037a02ec02b877d0ef6353403a80eb27a61f8c3f487e711fa239447c87b90fa61fc40b6816f0792365c26184db1b2a36646c9846f006a01a21e4c075037a1d343a085971b3a07941c28d91273a0f2425180a8849306f405d80b90efa1d343a0877b0efe4b4c0ee81df03a60924a05940f278a0e149c98d911b3a359ca069395054a0a9c013802b030e131c0c58d9700ee4f6c1fa93ff1b1a4ff49f388e51a0e1f2403e53dba81a4e4c0f793c3100e4f6c4728d1f0f924e3c03e8d06a81f09240ef940f278a3672a07c24903a607740de80bb0172015c3be877b0efe4f149c98d911ace4e1ca069395054a0a9c013802b0422061c2638d7b0316365c03b940f11fe1f1403e8d0727ce09c46c6540f8f9e200c05483cd03dd503601780311a0e4e3c68f540b84924b4c9e28d34a813181c28e54078e360c4aa02d3d91a650926124940381720994a00c25f1af94b2628192c8a7f71c6438a8b958e561a12124c1dd04be2e5405c80ad0626074c12f826d04924b4c0ee874d0e82091c1c281df27f535de6bb872b1af14ffe3be877f16d20f2c58f53fd900e1fa40de80570efa1dfc094812f01ca17540c3818b03e14fee9fc93d90f06361c6c4872b1b16361430b87930c0e2dc2428c8e510a14fe69ec8d64a7ef032c0678d7284930774124835d04ca097c68bcda5172b4f646bf424983ba4b4c124849f84ca4fca124d2d3172a33fc01781df1a8a4fdc0ee8d3b05ba074c69880cb037a015c05c93f901521f3c47f87a70f9a23f43e18163276e02b43be877f0492127c0c3818b00fa0a9c185449fa5a6074c69880bb0efa1dec01480e501de131c00b8d171a7e127c0c9807e972b4b4c9c7825f1a662e549a453f980e64f9c67f53f789fe34f29fac4f509fe37429f9cda506ba34da5cad2d3172a34ca97ad30f0fe135f63bd877f25ea35f29f8c2e90e314f6610893d890b723e442d53ef8e5648ea9f6c85310d54fae16a93e6a7d31cac18953e78ef61dfc15b82a0a7cb1dec27793671b420ba49f1c72b0e294d0e9a180a8a7c3012c15e93df842208ea9eec7cf015148ce054851d24661f329c9c0cb0186359c9c98d06a7b703a40738d4d25a634d29bdc77d0efe4dec09480e5030d4f663bd877f05660a8a980c20f26014f5e02b80c327ad347601780311a3a33f49a48d20a7af01f403493d58f7a1f1a9e9c0eb02514f4629485d50b354b0603192c0a7434e84054482b920220aa9e7d2bb01de06ea9e6c39306912aae153939495032aac3cd8a80a7971e143c0877b0efe4f2616993c785c60a9256acb110f362b529e2c77b0efe4ed2422c90110894f0e02b80cb038207bc09493c1a61e20129dfc889277b214c3e553bb8c3617ca9dbd3b7072a210a9dcc797184d4d2606d82c726914ede3a087748f6b1ed444453b5842e0bac15253b385ca09429d8c82f102b23b440a53ad803601040dd8186a5cb4b940fa53a191ca1f4a421c843273a4e92960c2e525814d6e101861aa483096c6bf4b958f0a1e0c05c80ad03a64ec418548438ef61dfc42192410f362e52421c77b10862cf4421877b0efe0c749d0822107ca4eb41c393b326b62b529d9c397275b4eb46d853b1858e06ea9d0c7850e9a4e841a6877d0efe0f946a981110232061a9d0d3a110861d243c0877b0efe0f9456a8d7f0452306432b86ab0f2e30929d0c8430ef6309a421c7490f021dec3bf83e5275a36c49d0831d073a210c4818829072e1e6c5888335044208a466786570d564e7a9d7c7a119854e863bd93a0a75b1d049d5c3870ee91f563ea80a8a753354c9698d3a911b240444653a786360cda9d1c31b07394e763bd877f27464e7492053a58ef61dfc5ca93a38ef64e8c1e383d3184d4e8e3bd8b8107962cf29d0c79b17014e7e3cf8cd6a73b0f3c593539b86360cd29cccdc109fa372a9cac77b0efe) (ReplayFast.packedGroup 6 0x36ac9c9d2ef1ae54cfe0f3877f07d23642524d411098d1eae9e287ab14920bb4171931d9b2248c61328da49493504c3d58dcb283e079c3bf942514920fa49b34a498efa1dec3bf82a500561314264821105420a9c3a087490d124b240e5807500ae1e0405487cd11fa1f0c43f94272726136c9f3808d0e66508c2eb8a49267e146c98e4a498ef61bac3768bb702d229226e5d2311b951eae9e2941f0efa1dec3d580bd098e00ac3bf82e30546504c3a0877b0efa507c3a48689098e1024261942b0f26508e3c187810ef61dfc2768733011a508c0b48bbf17761ba45e054238ef6508aa15cda1285309946d747aba84a4f143d55425819a030c0678dab27ce34423d5d413078a4d9c3a0877b0efa507c3a486892592072c03a80570f021dfc05487cd11fa1f0c3d5879305420a94153802b04221314264942502d22efc5dd86e917821ccc9f39393284f00bc040542589920a9c02b80a90f9a23f43e187410e921a243c0877b01064e4c9f3808d0e66508e5288a4f0dd229329c9d3931a0d1eae03a81e70efa1dec3bf82a1054a0a9c0158211098a362c26487ab0066020468a541f8b2e507c9e282e32843365c1328da8a83f165c9f2c77b0efe4f149f2541385de504aa0dc4f100ae1014a0d541d80ae506e237845aa827504c281c77b0efe4f1415285031b39506606680c31a11505e43f8518a82b1dfc1f48dc0a827165c9ff93f8a823009405f540f85ea0fa2a05c023016a0a929c4c0750ef61dfc9e282ef27fe0a946ce8ddd0412084416e8d870066378c02b80cf09e202a43e788ff0f4e4e246ea540583ce0fa2a01cdcf27ff1dfc3bd82ef054a00ac3be8507098d4ff617780bea7f31dec3bf93c505de4f929fbc507098e00ac9f5c2ef05494f961528d9704224f8e12f8d82a7b71e8460553d3800e01a23ebc7d701514f0e6a285971a7d4dce9b98dd6a70f23e43d441e7a78a079a9bac05702554bce05680b9061537b628084f31bcd367e30392329a2f345c6e381d71ae935de3de888292034ce4979449f9b8e078c69d42498f9a02a20f3c249037a02ec05c80570ef61dfc48081e703c2075424f87150e364dd46bb8d4d1ace36446ce938700ea032c6cf8d8d07ea1bd637a87b29b3f079c0ea8d771ace032c1248d4d00ea4dd40de8057120236749c380a90f9a23f443f80bb0ef602e424f87150e36203c6cf8d990c0e121c28e4d779aee127c480826504da36b44078deca77713fc6ab4d7781761dec05c849f0e2a1b9c0f381d504ca09b46bb8b9501964eec27a8daaa777092424f93c300ea079c0ea86e701761dec05c87151aee4dd40de80570f6a4eea9e1cd4f101e35826bbcd771ad14eee05d877b0172127c38a871b172a369c6d5860708de14729bac49f03ce07849ba82dd05ae3694407826d1b914dd624f81e703c2364416c8d8d101e4f646cf82791af5127e0f381e1093e4d9e9b382df05c236429b3cda105ba372a24fc0b90ef61dfc24f8da1054a084412f8d8a893f240424f8d9d01721dec3bf82a50a07084412f8d86893f079c0ea81e10efa140c9ba93672806359c6c88d971b1a1e4c1fa849ea6eb0924970cd4d04ca353a281c2490a06353412493788a07079c0ea85031ace097c9fc45038a064b840de805700ea02a49b387cd11fa1f0c0f381d503c2092405c877b0efe4dd49e187932776165c15093e7054e4f9468753c380ea02e43bd877f05424f9c15393e51a154eee0f381d5049202e43c287830efa4f9c9ec81b71476063c9c9c25f1a094dd63c287830efa36446cb87930b2e4f9c0db8d07031e28ea98ecdd125ff199c6cc52e183ce07549fb41e783ce02e43bd877f1a6a0a94108825f1a6524060f381e31a6a099412f94051a6d203e05d80b90ef64f8a1e4d375015107f62808d6e83cf0f2440781e71202049c3a68741078a0e140fe46f5854e0a820fec24904ca097c37a825f04ca4c741ae81d927064b843f48b4102d2175c4fe81fd166d4b863be877f25fe2c7a5cac0bb0ef602e438a87190e921d045ca4d1783b207946b641e783ce240640783c90172099412f8d1725c24c72478c90111e21cfa9b3c0bb01721df43bd877f1af9079e40783c9024e1d343a083c5070a079c9b3938384ca097c6d693d91b0d4d9e0ec826504be4c769fc8d68a62b357c0ec8d4883cf0d749ff81270e821dfc3a585d303ce4c541e585dd0b022c7298ac249262a174c09387410e9616045b141e7878a049c12485d303ce4ffc97f83cb02d207ec50252ff8efe2cac2eb81ff1641203e1e48127049202ec05c877d0e9a1d043bd877f1a9a359c97081d9070a36446ce880f175e165c6cb8d7d898e00ac1524baf8efa1dfc9ff83c7079e2eba407c3c91ace07646ce80b9024e4b846c8874d0e820e141248d4d01761df43bd877f054a00ac2638d970b2e1fa63be877f166a302c1e98b8c893f165c60543c98efe127c97f83c9093e1fa40f28d9d0492353406581bd00ae4f4c3f188fd100207dc3038d988fd34c741248265101e4f6a37acd7d1a9d127e24f877b01721dfc150449f8fd2127c12f8265079207a412487850f06203c6a78d4b058e06dc37a480f81d64f0c0c586f48fd3127c12483c90172353407587e92786203c683449f893e4d9a407c18b031a347c9c193e7057a203a9b3c7e91a0e02e43bd877f054a4f9c108880fa70a))) (q (ReplayFast.packedGroup 6 0x1df43bd81c901521f4447c8865177e342c0708d1d098e009468fc2e3017d34763e888f910ca1f3c47f88710e821d2434484f302d601d468e941d1a3e4d4c33384a71b271334696d3e71a0d347e6f785671bd534763be840508ae37746f087931961342e279846f27f61f4447c88650f9e23fc43887cd11fa21fc3dc816b0efa1deca1c8d0b0986131c26483ff0a324d2ca0e4d0b88de13cc0b5807526e650749a98667095636746b386e928112efe22c845d07fe1014a0a93531bc121ae23784f302d601d402b877d0e921d043bd886b1b8e36440e58bbf1b964d9c3448667015232c465687cd0fa21bac47e88f910fe219428e85d908b92efe05e84f302d601d43bd85071b8210145de941b0cbe1994388872b1b912ef643188ff10e2129c2668bb9a7ce342a435c46f09e60bdc03a8057039221ac9b380a90f9a1f4447e88f90f7221945de8561177e2ee40a18069000e00c4a0e8d2d0cce347a5dcc0b702c6079c02b87850f061d343a08bb902820df40a38069036a00cc68e4bbf817a140c9ec856f1a66097c69a4bbd8fa223e443287cd11fa1ee423784f30f57015c3d5486b839213cc03a805710d62ef405482dd1b3a159c6cd4bbd90d6141c0e480bd08de13cc0b5805700ca1df43bd87cd0fa223f447c87b910fe21945db941d0cbe1c4438d872b0a3a01a424b8005188617649c4486b8a0e072405e846f09e601d402b877b0efe2ef405482dd27f210149f382a108b2341c153886b099a4ef4a134bbd80ae1f4447c8865176e11625dcc0bd0ef61dfc98f4bb7880a4fe20b5cd93282205ac6f88bb682d705ac0f38bb725da50ca5dbc16b1b2636fa25ec0a9261604aa0b5cd93097a05ac6f88dc28f5701a40038458893b1e043bd8dec82d712f45df849d1b261eac03a8057176e372c28092ff1742219447c87d1015205ac3a087490d121e046cc87330cce2ee25dbc4bd03ce364c3bf940f1b8512f69e2846f09e62efc3be87ab03ce12742fc85ff0bfa15846c9807500ae4bbc6e58ba1176e05ac054933909792ede3a087490d122ef45db52ef88de015c17792ee977f4f145df52ef89e61dec38a87190e36197ca024bbf893a364c3d5807500ae4fec6e58501177e4cfc97f886511f21f4405481bf25de4e4c6b652efa5de370a97fc5010efa079c2fe856100ae4bfc1ff8405282a4d4ca0f845ca82b1df43bd84c6a67f0b7c6cc52ff8a021df40f385fd0ac2015c97f845e977f364c24e93fb1b962efca0a8057093a1eac3be81e70bfa15842fc85ff1b264fec6e5846f177e12f428087410e921a2403a933f176d50563be877b0efe4d4c263802b278d2ede2808bb7280b117491a851c897b14043be877b0f9a1f4447e88f910fe219428b845908ba13241ff84bd26a52efe2378d93093a4fec6e585010e821d24344877d0f56079c2fc85ff0bfa158403a8057080a1164430886511fa23e443f87d10a3a145c2508bbf267f05ac05482d505be4cfa5dfc71b0ef61dfc5df86ed1771127624e8d93280a36fa24ec49d1b26370ca02c77f017a501299cc7d111f221943e688fd10fe11bc02b877d080a506c22c86670ac236342f98723267112769e287ab0a121e0424e87331b26372c28284ef0e921d043448d0502d62ee45dec667177a36325dcc77f176e2ee2682cba11a092e8e1328d9697430b6c16f8d8c893b4f146c987ab0a12372c28280bd03ce1d243a08689288250545cf93e71b26342c24e92ef037e340a5cfc7830f0201e426684e90ef61dfc5d08ba30de62e7aa20c7ab09de01d40b58169288651049f3849d9b261eac2848dcb0a0a13bc24e8d06a887364c3d585091b9614142778d97093b0b7c24e5441805e1014266807f0f8e1f1447c88ff10ca22043f74d939b2650fe06180cf019a50ec6d5543d80c60b9405f543ba7ce3442a14d3e71a29508623d8516a707072403a9382a83f11bc6ec53d3816202f4185537380ae4f4a99cc5ff0a3937b617987150e3219e439b47ef80ae1df423784590fde145a6c9c1c90f5601d499c8d9327fe37b49b94d938efa079c28285fd0ac21dec263840907fe00ac1e280570efe4f149ff82a526ce0b8c05487d111f22194a15943300ae116422f84690cce364a99cd42926724f14a1482e103921eac24e943305c20724682d42100ea015c05487d111f221940f3877d080a34146c6941f017a17f42b0845908de3662a0fc77b0efe0a9410893849a0b015c05487d111f22194333941b04ca36aa24ec07500ae02a43bd877f05c64f649f382a1054a0a9c1048d051b9e1f3c47f87a70f9a23f43e1807500ae360468680330939341603a805701521f3c47f87a70f9a23f43e18d050066097c6cb8d07080a507a682c7cf11fe1e9c3e688fd0f8601d402b8d831a0a1014017941fa83e01f2a14c7ab28624f146d0942928734f146d0825f273950c69e29425286a50c4a1bd4371b9e13c46e8543789f213cc6ec543585b20b746c65431a84a072403a805701521f4447c8865286250ce6ca82651b4d50c63be81e70a1217f42b080570ef64fe4202845f285f197ca16c2ef0e31509628493fb8e921d043bd82e927f54e0e075835d26c92ef63c0877b0efe1c8c3998bc10de62ef23d5c7ab278a4e0c6ce53e785c64f9aa11c1e70efe4c0a24ed42700fa1274a0fc167002d504e0588312a823032c06680cf1b86) (q (ReplayFast.packedGroup 6 0x218602b8d371a1636320b5d3c502d5142e1fa81ee82d712945d492d30a1635840b5450b894a2ea43be877f03ce0624013874125a61d2c5df8861093a4d9c2528ba925a635543be877f03ce062401380e5177e240402b89b901521f4447c87e71a0a1274252936717524b4c3be877f03ce06240728d551202099428549b98e961d042c087490d1201dc6f08d3f1bba4d4c2b789b88a1736a49f98d370a1601dc9b24bbf8ef61dfc05e82a4893b12741778bbe82d705ac0f3877d0e821d2c4308cb29aab079c06580cd26365062682cd3526be04aa5dfc77d0efe079c0c480270ef60a92430c57d0bf9127643084a5093a12945d4c16b25c1218625281e70efa1dec3bf80bd1a0a05ac2848cb3287e13bc05e80570ef6353c6ac8d5b1abe355c16c8077175e11bc054865f0f9a1c4447e871b10fe14743008d5c894b12941718bbe894b4f142528ba903ce374c6c944a597521df40f384a50bfa1d043a5886125a615f2252c741094a1d243449367175205ac0f380570efa1dec6598d95098e00a41ff8409257635546b18d5f269e11a4280879308b6277443288f90fa250fc0544d959752079c6f28dd31b293796252816b19664d9c5d481e71bca374e1718dd29bcb033c480816b1ac635346ac8667175d374e3c287830efa1dfc6f24d9582d6356a6c9c16b1aad2ea605e81e70efa1dec3bf8d05175135863bf80bd0ef61df40f38d049a170d740944ba9a78a21860b58d4d02d64de2252c16b03ce1e143c1877d0efe0ba4a1f84a51aa6370c9718189004203bc6e9816b2752354c9c8805709de141c2848dc11b8e36fc2028d94894b12949e293fa894b1294a1f816b03ce1df43a0877f0e9613bc28385091966364c4308d5b1a163764969818900ee35042c080e50ade32245d483d51ac1364e1748d929ac30f4c9b24861a78a141c17493e505d2079c3be877b0efe34140b58509196613bca1f82e90ef6353416e8baf0cbe1994388872b1ac11296a1f82e902d6079c3c287830efa1dfc4308d531b864b8c0c4802101de374c0b593a91aa64e449db805709de141c2848dc11b8e12946df4de5a5c6062401080ef1ba7374c05f4861a78a21826e9c0db01c206ea252c4a51b2b11bc2b7806908b2362697887b8977f05ac0f3877d0ef61dfc6828d5290c34fec5df82e902d6141c2848d891b264f9465982dd10c12efe06180cf2875218603b84ef05d205ac02b80a90fa223e44328bbf1ab6342c43092d3264235026c9c16b03ce1df43bd877f1a0a355a6c4c16b03ce1df43bd877f1a9a341698f8188977f05ac9db84a1177d32ce0e681d11a8a4b4c6af4bbf80ee11bc02b877b175e02a432f87cd0e2223f438d9416976f4f646c14baf80ae01dc99b941a97434b44431416ba87e05aa3f4cbaf0fd11fbe1fa87e88f4b4c646d7416ba78a1e940b582651b311e960b587ef1b5505ae0b584f709e613c4a018dd682d74f140b5450391e2232a0b5c7ef28661fbc0b5877d0e921d043c0877b176e1ccc2818df10f4a1a246828ba11b1a199c9a38cac8a074f143f78781176e1ccc281816b00ea015c3a4874126ce1a245df80a90392372c6828da4977f1d043a486890f021ccc0f3877d0fa223e44328bbf0ac217f46598deb1a0b1c8c5d04cb38e821d24344877d1b4a36346d78dad195f1e4c3338cb0976f140c3f787810ef62edc17a87150e321a9439b4bb78fde140c24e81e70efa2edc5de85fd0bf215842ff92ee976f1fbc6578bb7286a0b5c6c84bb78a0601d402b877b01524ffc1778d89176d32be3f78da527fe0bbca188d931b59140e9e285028a1736b42b78d368a071fbc0b587490e821e0428187330d12142c0e48dcb17421c8c6e94ba18efa1dec65b8cb30de632ba285c7ef0a06142c9b38ba10f49142e3f7877b017a1dfc28182a5005601d402b80a90f9a23f443f8d951bca142c6828deb84ca36826f2c46f0efa1dec26284c90a321c8ca154503817a079c3bf85090a060fa45de45038efe02f40f383e90a05374e05e8d95a8023632281c509017a140c28380bd0fde4c746c9c46f0fde01d402b877b286a02a43e68bb711fa197c43f87110e36181428e4d0b8a12378a3f7d3c50fdd2ef60e481cb1b8d2ede3e888f910ca2edca0e47ef83ce1dfc97587ee90d7181c0fb47ef8fde36649ec825f1b0921863bd865f0cca1c443958de48fdf342c3f78d9110d605ac0f3877d177a17f42fc93fb0ac217fc6e58dbf0efa1d243a0877b08de2efc333868910c232c465688fd0dd621fc28e4bbd82d601d428485051b7e372c6e08667080a2ef4a0d4d1d90c621c647f88708fdf1fbc685c4ef09e613dc9fd8dd68fdf21ac3f793fb26ce1df40f385fd0ac24fec03a81c900ae02a43e888f910ca2efc3e688fd10fe17e42ff877b1ba6121428b84c91a3a130c6e74bbf80ae11bc5df47ef839221ac03a80570a1214149b380a90f9a1f4447e88f910fe21946858d951b2e10146c987ee9a1714242828d0b00ea072402b80a90fa223e443294390cce4f64a0d93e29b931dec3bf82a11b030c2405f486b90d6342c6ca4d1d899a4f9c6864d0b84be4f646c0486b82d601d402b877d0e921d043bd84f308de21ac9fd93670d12342c6e38d911b96072c33380a9196232b43e687d10dd623f447c887f10ca14742ec8bbe9a1721ac9fd936708de13cc03a81e700ae) (ReplayFast.packedGroup 6 0x844169858101b2008c05d87190e2a2e7c5ca8ba293ff1e043c2849f0ef60bbc3bf82a1054a0844169858101b2008c05f850914522edc0aa89ff0b2e36ea5dbc77f05de1dec1528211174516063bf82ef0ef60a94108849f0b022de66cb8da904b6360a2c0c49f0f021dec177877f054a0844011801d0b0202b405d87190e2a2e7c5bc8ba2973f008c00e816b0f022de467345818f021e143bd82ef0efe0a84152821105a6008c0b585810a1202fc06b8ba319cd16063c1877d173e2e8c30b8bb71b32359c2c08d9c976f1d343a08bb9070a1fa42cb8bb697732edc2cb814d13fd2ede12d8d86974705ac9b68ce4973f1e0c3be877f1ad236b42cb86171b56181c6008bad0796329a5cec04116992e560208b798e6e2d363538070945305ac6738a291b592d260fa8a1d142a201c25193a0968f1f4c0544b1f8e9a1d046d68a398b2e27fc51c87e88fdf1fbc4ff8a39829a0e12515c4f126b928a62cb815513ff1d343a0837d0fd127ee27880a901aa034c6b4458187ea165c3038c00893f1d343a0877b0efe1d2c2c080b9037a127c6a98d591a9a01dc02d82dd172a358c9ec93e7054213f46a58d01054e00e44fd8d55018a4c546a485d30f2607541c28d2f1aba15ec1ae856916c527ee2668d5a9203377c1308bb68f4f1df43bd877f164e2c7c2508b18893f01d42c081bd01764cb49fd890126ce27ec6e08d911b9636fc65a84050cce127c69d80eb17724f646bf8039002e1e9c47f87cf10c602a499080c51a2d127e6c880bb27f6372c6df86670e821d2434487850f061df409381d5093e35b42cb8bb927ce063c0db8a3893f71d042c080bb27f61d24344874d0efe27ec6cb8de126a627fc1c28d3f06ba2c945be83cb167527fe6ec878303aa078c6b886171bba181c3c98cc093f7160405d93fb26ce1d043a689fb070a28ac0ec93e70e821d243448901265a1e143c1878109d206dc5148b471b32341c6b384cd173e063c4ff83d314592d1e3c0878309d22ef45d18b4c94571d343a089fb070a1604996807501721dec3bf93d927ce0a841528b49054e08246ca49fb8b0202ec9fd936712024cb403a874d0e8207540f18b4727b205341be87e90b2e361c6f18d7527ce27ec6894a2980ea379ca14939d1af227ee26680c900724d122c0c9fb0b02358c6a68d591aa64f9c3c1874d0e921d043c086891aae199c51483851a5e0d742748b4c94531d042c087490d1227ec6b18d4d02d6337c6ac8d5327ce1e0c3a68781029a0df46a884e906aa2de24fdc9fb17724f646bf80391b22016c2c093991b8201d49b3877f0ef60b8c15282091b7e10145148d3b01d6071c00b87a711fe1f3c05480c91b8528a66c885811b9636fc33387410e921a240b58ceb177237049f387850f061e042748dc3028a052426681b91a3228aa4fdc1c900ea16049b3874d0e921d0434489fb070a28a46cb8d3f1bc24d4c1ae8d0494531e043c193e709d24f64171877b0efe0a8415382a500ea072451487410e921a24480932d04122e745bc8bbd1a6a34b46cc8d7b06ae133406480391b1e4d140aa8d66977b1e043c184e906ba350467f8d3d099a2e7c33383d318d12de69f3877b169a2e8c6968b791b312d363be877b169a2d9a5d1c77b0cce37446868b79899a2d3c3798b52969b2de42508b4c973b01d46a38de728524e746eb80eb173928a6480932d1ac127ee3a085810e921a24480932d0efe1dec17182a5004e008c15082a727ce4f643c287830e9a1e045de84e91ac2037c0a680bf06fa05040a281490bd606e468c89fb1746315c6968d9b1b32359c3068a29099a218262bc3551b6635ac6db8db90cce183451f49fb8efe28144fd83cb13f92ef62c0877f0ef60b8c1528d93168f1d043a4868902d61df46728cfb19de17dc6578cf68b031dfc3bd82e3054a4f9c0b587830e9a1d043c0874b09d237242848bbd1abe355c6a98d5919be35346ad8d011b2613341c28d2f0b020d742b78b46977b372428487810f064f9c274877f0ef60b8c152816b0efa1d043a58bbd19d637046e18bb91b8e36fc6c984cd0b2e34ec2c0856f18ad37263bf877b05c60a940118dc90e292ef603a8bbd0ef60b8c3bf82a1054e0a949f393d9265a5094a1b8d611b26374c6cb8d3f1b9e37646878ddd05ba0d74075856f01924d926e9d4250e821d341c2932d00ea4f9c3bf877b05c60a9410482a1054e4f645a48d9581d636542cb87e89b2b378c6ea8d871a262e762028039099a03240408017270e1f1a5a4c7810f0613a43be877f2786350467f84cd173a31741e98b489ac305ac6b08cf09b27009c011874d0e821d2c0a6837d0aee05026b0c16b19ca33cc6718cd905ba00e426680c91aab4d0c0404bbd977a354ca128cb2977b50945de4d0b93f60f3c5034d058f1e2df25dfcd3506aa34e25d4c61b0bf12e8e6d083551b7926e60b58ce101a633ca430cd9706aa36d23efc8e50fbd05aea11816a893b13c46ad416b82d61274252d3c51b211276252923102d74f140b541e78e4614620b5c4a502d61dec3be81e70efe2ea40c480291ac2131a0b5d3c502d6364c969849d039a34f224ec4a502d612745d18da6893b12749b384a502d6364c43084fd247121869ca82a700ee1df43bf81e703120394971818b1aaa4b4c02b80a90f9a1f4447e88f90f861f9c4308265281a01f468382bd2709)))) (q (q (ReplayFast.packedGroup 6 0x62c6a281df25c5203e3f481631086128c03b943525a61bd40b5877d0efe3394673935519ba33841ae81cd07ea02a43e687d111fa23e440087e7101a336c0779369030d2036073812886fb4f141be47a7805211321bec1fd0efa1dfc1be81d30312009c3bd877f278d1c863d387e88df31be45df437d83fa0df40b58ceb0e821e143c1877d0ef61dfc9f382e3054a009c0c381bb02a61dd22c0c79f03ed127e2c087e886fb07f4969874d0e820e1424f87ef0e424d9c06f805f02c6210c3c287830efa1dec3bf807108c24e549f382e3054a0a9c01381870376054c189871b01be017c3c187810e5e13a45a6837d10191fbe02187ee901b35c46f08db510c24d4c1f88b3a8fdf1e143c1877d0efe4eb2390c2e903fa4b4c3a68741070a127c0b188430f0a1e0c3be87810ef61dfc9f382a509d2009c95d8187101e06ec0a987e90fde160625087210df216023f7c9011b2d0df603b837c8fa74e3c0ad47a78942160237cc35706ba363a2c0c6f9165d0df61be87e90dea128c2508721039a02a42c087cd000a23f46aa887f0a323442390cd351a6234e41f88355165d1bd602c805b1a69160605487cd0fa223f447c887f0fce1464094835d1b31127e0b1884325a605ac3be877b0efe33946788ce119ba016c16e807703860d7424f8cfb09fa4e549ec93e705c60a941538ce319b2009c06280391aaa4aec25081df16d21e4c67b449f80ee016c0b5877b0efe0ba467989b909e202a43e888f9101a127c994824c893f0ba40b5877b0cbe1c443958cf90cca33ba0fed3c503f912760ea80be87ef00ac22643f3994e1e6c60043c981be0b94189437d86fa35cc0648d0286fb034c0628d1083fb127c0fe837d1a9e05ac66f815527150df60fe8d59093e354ca1a8d4f1a920fd41be83c91ac6353c3a487410f021ccc5148d5a8793354c6a6849d01a2070c02d807701521f4447c8865079203440e1805b07ea1dec3bf87b3054e48921e4c5090efa1dec38d87150e1e02e432f85fd0792355a1bec49f03fa354c6a694351a9e35240688d5900ee070c02d8d5f277602a43e688fd10020fd46af8d4901a221ac6ad41fd893e07f41be8d911b4a05ac675815504c636c21bec1fd093e37041be83f71b4a36443bd877f07e60a94108924087e702e405e83f287ef37046e385971b8e372c6b68da50f061df43c087331b86185c303872319490df61fb837c87fb017c022807087ef14240b58ceb00be1e043bd83f3017202b438c87150e6e2e745ca43f38f061df45d443c98ac24c8a1becd6d1b4a371c2cb87830efa370c30b860707fa30020fec581093e1e040fe87330e9a1d041e483f30dea0df41fb87a70e461c846cc47a78efe1e965cb8c2907a62cfa390d3a50e461bac6db835516811bd60fe816b26c201d40e4849f0b0207f43c0873307920fcc37a815502d61d343a0877f19e61c8c0a5838519ba0d742fbcb2907962e0a1f9c74d0e8236342fb837d1b460d541f98b788df31e9c1e58b52879336bc6d083c904c636f237ac15502d61dec3bf8ce500b64c2415382a304224db22fbc16b02aa339a1e4c16b02aa33ea0fec581093e50d40e480750e9a1d043bd877f03fa02e41e48d971b5237846b8805b07ea03443d28ddd03c60e1469f93a506ba2d0437c86eb0de90f260fe80b9093e16043bd877f0792078c1508b95057a17dc6b38b9f1ad117de153874d0e820e143f49435039201d42fb83f501a24e9425187d30fde34d402c87210f651fbe9d2805b0f661bac12d8b4106ba34ca3e9c7ef1b4117de3a68741070a36346d793f307f22de21e4c49f02d617dc58f8ce683fb127c2c09435039201d43be81fd1b2e36a46f08d7100b60fd406887a51bba28e441285f91692201c47287d3079128e66d48d7101a201d43c287830efa1dec68781b7172a063c05e8a21143a17e437c85ff25c91e966b88de1039201d43be877f25921e4c0548c0b17321f340b488fd100207ba0fec49f0b021e0c3be87a50bee07f451c8d6717521dec3bf80bd05420af45cfc25b1ac92de63c78b40947350d41fa8a391b421d243a087810e663664514c689145128e606883f5039201d43be805b147213f405487cd11fa20044128b490bf1209602d877b0efe02f415082a7057a209412d8d849473016c06883f5039201d43be8a390bf22d2440388e50fa648e40544b498bfe07da51cc77b0efe02f415082bd0fdf096c6c541fda86a072403a87850f061df40db8b95017a17e42fe85ff0ac21fbc6b38d7903fa340c02d80c701521f4447c8865264a35ba3f7c1c900ea0fd40688a391a0e063c48687ee9473072403a805b0fde063c68a84fd01521f4468688f9080a199c432845e8fdf1df43bd8b488bef16042fb8a390fde2de46ce4a398e9a1d0451c8d748fdf1fbc5bc83f50e921d043448dd50cce1e3c61147ef8e9a1d046f785970fdd17de0b5877d19f633842fb8cf707ea1e4c60547a5a86a072403a816b19ce36346b487a51b5e2de46d68b9f0082035c02d816b19ce017c6d58da713f6101433387d111f22194038846108b52e7e02d81c900ea1df468480c501521f4447c8865172a02f42fe8561264d2e563c287810ef61dfc97b82a096f31d343a08a3894531c8c98649ff8f3228822c0c49f0ef61dfc17782a5042216044ff8b788b031e043c2849f0ef60bbc3bf82a1054a) (q (ReplayFast.packedGroup 6 0x6026a0c62f0e2934fe38e86610dfd34f603e8cfb03e134ee06f8d39808e48f269bc1cd06ba4c4a69ac651089a16fc2ac4d3381de074c0ce81809a6308f41df8d2f847a08fc19183488f9b032401d84d1010118de31b87cc9a5b34b427a84ff23e134b690284f323e534ae3c4872e9a5317343c642cb85961e32692c2e70621348e162830a9a430efc1a34d1b914a166268cc36b07d5345e27a82489a2b01840f080be9a274f5403f4d11a60a4b9a687c6290ca93436174830a893b018424e4cf583ca33d2684c52b2571341e30685169a0b100422c4d038e0e02fa680c0ed028133fe0f8807f19f74d444014cf989c2112a67bc509177933d617a924e99e71f743e34cf1a5ae0432677c12902dd33b618d839a99d7134403f4ce980560902673c60d03e1339619f824099c704ac96e824c99c304ac3d6d25d0f59337e05780ad07d53376453921699b700ac2244cd9842a08fa65ac6030ad207c49e0812a996704ac98287d8995f15bc0984ca584924b9a62bc249282d2efe2a3810c977b0bd438b4bb98b961e3258fc0cd090a2c7a5dbc7b110512ebe200845a859f012c06c82cf175306a40474ba385ea0faa5cfc6510895226644c880a973b03ac0df87c70f864c3c094931302da0d441cc83e2972b194411e4b79835206ac3c64b4d8b8e081a270c40d08161d52168c04b05a2138404947d185a21f425a4c1cb04912c7e39184f70a310e0e41a882886f70dec3a38382920701cc6aa48ff80a2492247ec4f9175d23ee067942091f313d4a0448f785ba4e0a47ac4fb264123ce03993d691df1a2c93248ed8efe49a2406c1c1101923a602f8b4c91cf07049ba48e589e65072470c073284d236e242926080d3015c034416d80ea05b2040c07301010216039808482df01d40b7417180ea05c222dc05d08b501f6039807c895301dc254445980ba116222fc05d08bd117602e845c849b016c126413180b204c2095c059025504b602c812c825f016409744a780ee129a03fc07300fd020e0398082895701dc25548cd91f623ca460c8fb119920e647d8838917323ec46047a991f21ea244ec8f91139210647c88408fbb23e43ee424991fa09223d1c8fd0f4521be47e88e090ab23f4437484d90aa2132419c8551065207e42a881e902f215440b47ff90aa1ffa454c8b91151226645c8898912722e4449487b917221ea3fec8b90ff9235647688da919f23b4467487991da21e2436c8ed10d9230e47688c28f63240c3d8420d92060832464c90311a922de48188c890a7214c47448b590a622da450c85311412226429888890bf214c42f4625916a1892469c8b511cd22ee45a88d291672394459489f91ca227a403c8e5100d216647f88588e7f23dc39f480b91ea1cfa3d8c8ef0e7d189645d8624841b202c10640178f62005a3d6c7ad002d1ea63d480168f471e8c00b4aab81d6016497e47cf837e1f3a51cc063276528ae3b292b494531d9c3ba49fb876e4a8a4dcc05324790946031825084b3018c12c425580c60952129c06304a5095e0318256876b1dfc1da45b58efa16d22dbc77d0b6d16e63be85b88b671df42d9414180c20502367c77b0d9d01c602f80708b771df42dd41ef893607ba480c1c9196521d63b2928890d7011491f486580c64862430c16b19f5210e0b58cf4904b05ac679481b82d633c2407c16b19dd1fbe0b58cec8fdb05ac67447e982d633923f3c16b19b51f8e0b58cd88fa705ac67547d1859e1e323e7c07501d206340b647cd8c6a00b23e2c6d50f191c8615786f9905e1bd6476881a83671b4439b41b183661e2c0d844a58ece1dca251c6e309c5127e0ec85fc870b4c3c427437d8bf217ec29985b883df02a43bf81ef07c907f6429887483df1dfc05482e70e821d340f7838103c20fa20f7d381015104a647e87ec81534f14054837d025236a46da82631b2d04a69e281291b2202a40948db106fa098c6d24129a78a07f40b1874d0e824b4c054837f108604a40e992df0f061e0437c84e90e4104a61be80a9025236c46d28263094904a60fe80a90252058c3a6874125a60dfc42193c5093d04a60fe80a925a61f4c3c1878109d102a61be81fd02d602a40aa8cf119d601dc0e992e3033a062c96f92d302d6339c66e936f19b2336c16c8059039a00dc555807d0f8a23fc3e78a2b19e502a69e2837d03fa4b4c0b1816b0dea02a49d48ceb1b8236446b68da50382054c03b80d105ae348c0738dc502524b8c0ef8dc727ea15a425e41299b8a35b46c882d703821bd40c58dc301a201dc515860d25d21f32054c1fd25a61bd41be816b015233c46cb8da926fe35c469f815306ba03441fa8d25101a1f8c6ed88fd100207dc3068dd8815307f4969874d0e820e141be87e9286a058c42186f500ee128c0f781cd025202b40608861015104a60fe837d25a61d343a083850fd2058c42184a3101e054c3f7805f094201c423092d30dea50d403b81ef039a20943e687d111fa23e443f87e710c2077c432818b0252039c6908d271a5234ac300851701a2346a432c1cd25a61bd43be877f030e4dec072835d0256366c2b48d9c90c34b4c37a877d0efe4b8c0c4818b01ca04a2412c07713f602a49bb8daa825307343e687d111fa23e440087e702520d746c68d6726c6142a0f7d2d31a6234dc0e180d107ea02a43e688fd100207dc0f78d430c06) (ReplayFast.packedGroup 6 0x129a703c1c7264538161f58e8a9bef08a49cd4df59bea381c6f9818f1c0937d66fa8df7032238a26fac193031a37d2a2bc22b0c8d515603f8cf399e60432a29c9bd1cf5514630f8570a89f188c2b8542587765092a26c6d90ca9512e30f863e937b11bc23d91a4936f26f435289b6a893358403f54478dc21e32a22c05f1d5e11bc8fe540d8ed20e4ca0654438ed20e543ba54418ad63f7a6a7c4011a9d50fe8628271224550ee031805f08d6121472d5439928e0c0c4ab543784b639baa1ac25b04be39c26e4cdc9243150ce18c82290c3e48643b092d4a86314ac2be4d418d0a3504343542b8ed21dd24dbc9b70496253aa14c9970f3625aa87dc22921f5273ea1489cf0f42263aa14c7990f3625eaa13c7690eed39ce12d8e72a47b0f0491e54258b8605e40da5423876e1e32a10c2b30615507e2e1878ca83b3ebc706826d1f31506684993a6a82f018c02f8e55223e09c4860541184ca097c868540f8dc208d46e3cdc7068d50360318061063e0e02a04c6270d095016132916c9ceb018c73a827b04ea42fa73ac06300be394c1378e3e913309a473a45718ebe22642b847ab8f7e219c23787aa9aa7070c6a95403854a0a7c193940187720ed29fdc40108ca11629fcc5cd0aad4fd605880af0e314fce26d93e7881212fa9f2c0e9032205ba2d7c5af03114f8e95b8250a7b3023c04992278776489a9ebc59702e14f560e380eb02614f1e06c819f011d4f0e29a93bd88221d529ddc0d700e11b1e28386c7082213029dbc8d5114d4ece7c68f910ad63d6a451c8a3032d4eb63b78754a75310749d2c6210c7d4e860eb92dea73b1e243c381b7036a01240495399896a13aa9cbc68f0c3e18fc269887b1189373e32b865500a6373a9cac42b087600b23d3c01b0f4d4e4e0268096a72318843208dc99b92231a861c7650d521dda24ac437092940867ff911f06ba45a280bc35721853ff6810901706aa3ff29c7c2270c8d140e1258502a28f468480f835b228d4e2e288841923d14e264059387912615229c2c89310154e0e36c878ca6ff173c274537b83d206529afd35f10614de63209377918620ba9bac319066d4dce2e28da8a6df3ddc0c78ebaa6db1884320536989421ae29b1c6970c811aee31086baa6c314ac3b3857ca6a7152c19b909390662252829c6ab0ee519ce33987549de7089c90c4edfa126414a312cef31dbd005e31280169de74d4c7bd81911de540d642288369dbf3b7c81a535f9126152a9aec02f00d24f544705355832606347734edf9ed6064c76f5353831a063c761534f83223bea849cf2b031e424a9a6c2eb2697085c12952dba5b64c4a9a3c2e526514d160268092a6874d641cd533f843a4ce610f8754a653083c1295327881614ac22686a3088d4c96333845ca64703ac25e532184fe4bf489e531d823a0d3a98dc0cd019e4362856d31b0c021834856531ba3da181c855531981b60adc049531583ba0ec40c0531181c2075c05f530d81c24c2e0ec80bea6130b8c15992ff84220a7297ed2fd1ce609a489552fd84fa098c13d8e62a5ef14cc6cc52ef8c421912976c4cd09963b126a5cd4b08b14bae45087c0a5d300bc266807ea5cf11bc22e52e58b2e129a0b6c1c701d605b2971d3d500f94b8606784f109792efe01f8bbea5bf0bb405f52dd819e121403447db88fe151c3ed8068a5a7039c0758eb6a5930b9c1f547db8fb6043295dc0fb03114ad60eb83ea897b016425e52a381ce06440e3816d25ea04aa93dc053005949ce318876d0ea949a605880af0e294996280866108b549860ed80f50281493e0e09311025d49261d8927aa4831da41c98774862b036c049430d862a02bc186523d8b9e02340dd43ed85ce0fb291cc5c50c3548c6125838d225d489689c83571ff1486630f8640a40b14842c1854aa3e719ac6f8c8b7117937be30f934c9bdb172430a4deb872e379e08c83489bcb17142ab4de38ed21aac3bb4de18a6616d26efc0ef0301377617683ea9bb714b42ab4dd98da21e326ebc5090e2d375636e86b29ba722e446c444f8db21cda222c445003e113a6e8c04d09b6373e20484469b971dcc3a186569aff1aac6bf4dc990660cd26e3c7510cb537162f386129b870e5c3ba4dc18d5619546dfc7430ee536f6453887909ad36ee2df852d0ab136de20f84d68b4317742d04db58a5a15726d9c3cb073d36c635686549b5f14ac2ad4dad81c2184c0ec92509b571d3c32b865500a6102c2234da98a5615626d3c8c91031369621e865a9b474a649d346bd8dd61af26d0c88f108d367631486ce9b37170c6ccc1790b69365e21b92729b2b18b40164d93914a223c2a54d8d8c5a18ac0164d8b8e86196a6c0c3071b01361e1dc878c9b0b041c0cc4d83903e0aba6bfc6290cad0e8618d83a09af7084414f4d7980ee27726bac07500e607b40cb49dd8c421afa4c2c9850f3627726b9c5230b3d35c617683b1272d13f603b84fd049135be06c80be9adb006c11d4d6b8b8216e2281c5030cd535a602680909acf130c2638409248d35961a1804f048135869a888629abf033c06180cd1e4d357602c856f11ea497c0984d5ba60a1f0a6aac19300f9354e16c83f507b918be31786ce9aa317240dd4d4f806a11a422d8d4b9b1201a26a4cd49231211fc8c04d4988d211cc8c24d47808202426a2c5ef0a6616ca6a1c1db01ea))) (q (ReplayFast.packedGroup 6 0x34425e48438476196a3d7c07300ee3c5a02ad46d007a0404230806300c2017c02a847308d211bc4e7948522b6479ca3f81590f5e09948c847af82d602d403194910f1a4a1c162946485a3064c0c68ee8859701842bc80b701660b2a02ac055139d0b2e6dd85f880ab00f402a846508d6017c74980631cbe5214a36856b28fa040423080b528fe186c165839512e626dc38d8303247639ba165c06300be397c05a802500324dcc5cf844b1c9a1aac91d943680ab51b4080806100be056401e946d08c2017ca428ea708c613cc74a8963139e51fc4b282cb00aa07344d18e8a80ab039c02f805526261ebc3f2807300ee000c96b8e031d4a136c16842cb80be210c05a80c901aa380c73894910595268e230805f007a3a9c2318e95139e51fca368101016e02cc0e781c7288a38dca4c948928ea36ec6d485fc92cb017c0318e61016a02cc1a8835d1c09258e031805f1cc202d416b82df1ce24fbc7594311839e06a62b7812a807b06a401e831112c64624242918692c7258c01e42d18156009400c8091088e062c168496384ca50ea489c2a900f9244620e858523c50c464888461016a5244188891308f612048fd4913a3c2121c8f24311816a02ac012801926460c4437186e108912446488946f08c2009400c943b12261124328825f28e1244e489848508fe4782489d1e308f647da488c05f101e02d4488878d056a4a1a488c0b30156173c5a642d18a7e04320d4c1a928d906862e084e882db097c86a403da8da05b401e40858326031403f403d80be3a7402f8461016602ac0128019007a14fc2a38e91088e06840d48b4d010906a602f806125610216a3a805f101e1e3402f80b30042526c0428e3307560602042c05f00c2388c073812b0fca4b5c9a880250032111c26480ab293e039c01b92a3032202140858399054e0ccc1e141a188c200f429f80250032017c2a38e91088e1324a3a858900c2388c0738101016a062c2e781a91bfe00dc16881a11c6606e40e383c102561f949a8807f018e268a168c05f1bfe040471c81bb018a51ea0d0c05f101e06843c641a988c2009400c84470b9e51d4031805f1cb60184711880f1ba2023474c8e9b00ee13c41658e6b05ae035425e81c1038e38e49e38e32807b017c0308101016600840d48cb31bfe00f47198183033e056201ec05f020206a46598dff101e02ac00c803d0122023c37182d11222244c4d981691b0e2592489c6e328be26940b48d8712c5244602f84df1d3611dc74842d19226517c488403d80be018471180e7038e04ac3f292d7196637fc080818b021a00fc01e8e911c920b440ac4d378b9a36a2168c0ab05a2017c4078b789967017c0308e2301ce34dc71981c71966527269bc03700be018471180e700c6396c0598021030606240c5810d0fb24c1469b83b11d0d268e9438e6a835301846dd89a30af2179c4e7416da8da017c0308e2301ce018c72d880f0202118405980ab004a008400c8561139e3a6c74e85690b0a11dc74f8e9128fe186ca4b878902da3a1c69b87e525ae06a4a508e33291e06046dd85b107724f647e58446a943017c0308e2301ce018c72d8d370fca4b5c0d480ab00325274a4fcdff0582023aa4ec037032204320d4c05f00c2388c073818b0352043401b8dfe82db017c05a80b3293238cc1f4878900be018471180e7101e02ac00c839907724f646ff8037032205b408687dd0fe1526605980212931526e02f80611c4602cc01081cd038e3a1c719949983420e940c05497a8fe017c4078101016e02cc3c694751b7617f2a3fc02500321714a3f547b80be018471181c101ce018c72d80b501660154a3d81f1100a200c98792d1101a34dc1a88e8707c60e641d287cf1c6551ee02f81931bfe02cc055805f004200640c5818d28f6023a67fc19319fd40e601b80c52071525632a94938e9e1572a48c72d2475386615480808f6b382c3338e18859702d405582cb0615146e3da851aa91f02cc01081890776060aa44c05f10861e32a3ed47d291211cca46c46f237d52268d99487890a46c2a42c05f290223bca42846b1d5552062399480a90b017c4778eb0a90311bc23a920aa8db1184a3689cf290e5214237846908e65224a4091e6a913521ca42847308de51b4a4489cea9174ddc3235489a90646faa42d46d139e521c230948908fe12148f094852361522623091b323ee11eca4291e2a90f273ca36846100be51f4a438e9d1d3611dca428e90a90f51f402f8461290e3a9c23194851d29521ea3e805f08c211ac2328e93290b5204a41c1510c35520601280190aaa51fe2e38446a8fb017c73d8e7f08d639f2a3dce3307720602a3cc4651cd551de36e878c903707040fb41ef83de206aa3ac0250032112c36f8446a8e7097c872543b80c6455ca1d9154a8e3440c2429100a8df51bc242848723fd51be8fb848923f551b6a36805f1c223f1c2428fc8a8db51b4239846f1f9d51b602f8e1508d6384aa35c867265e497499a800b025551a64178815050d39ce31386569cc739cc73154678ca23592a32d10f04be456aa31c66722b55186957833c8d0f1a1c3a18682a8bf172c6d4545588d246a25cfc02500322e7a81cc19328a93bdea2f903903223bdaa2fc193031a3b8aa2ec4b50d9d516e1ae82dd249d5166371808d09d94c8e01280190db61b642244e29880a) (q (ReplayFast.packedGroup 6 0x1b5c496822b055e20649ac899f12ce01d4361829b0b3a443482283b121da1a0e3c789e28c1f1b1426a459d8096090a26ac99b0c7a01d403b80730b3a13543078f4d1dca1a0c493892d134221244cf896707623cf43c889e2924f01cc03b86e1057e275c1148f088d071354307868291bf0a7c17782e30e691a0e03980770dba1b6431e8683047a3c22341c6d90dba24a2307c4d50c7a266c2ce88df09921e1c4958683125a26843fd860f124e246a307c07500e6065c0f48617139a18243078f548d0718f44cd859d1256237c26487290d05249e03a807324f223a405e8507053e0a84015821f098a05e42da8edd1dda3b8c3a289a691d3130c260802b081e366415146838c7a266c2ce892b11be13244ce863d1336167449592790db2135446f84c900e6249c34180bd05de0b8c2608735005623a41218929130a3c1c78886671dfd1a0e93c86d911be1324039829f0056084410f84c10a0e24a47838f111dfe199c4c288e90d05249e31e899b0b3a24ac46f84c9133200ac49384c1017a0a824ccc63d1336167449592790db21354039829f04860b8c4948df91dfe099478049278c7a266c2ce892b24f2135446f84c900ea01cc0158211043e130428389271e163c1c7888df91e1e3b6c77f846f0762199c78189850f261a0c3538998924f1b64494863c89ab18f44cd859d09aa249c06d82c3015e49e414f82111381249e16188df09921e1c03a8077268a02540498049137624b44d08849114e267c4b38927138a167c6b9851f0aba26b24ddc8df0db21324049804b0082007493c829f05c624a403b90d71c960994863492782f216da26ac63d1336167449388df09921e1c4dd80d90c2e1ca446f86dd09a926ee46f84c9125626a6049899d803a007c49cc4c1017a0a7a494c229044a24a2495c92711be1b743d784d5939a01dc03986dd0dc2275c6bc88dd10f61354302899c924f237c3c3807700e6277c49586d913a608ac1578819103a4a2c43d84d7082a107c4d487af124e155c295852d1271267e03a83a08f5f1e1c3094729815e02c414f802b098116764cd863d11be1e1c03a807700e6174c39489df12561b644e9822b055e206440e928b10f6167426b89c3082a107c6ed89a88e5326ec31e899b133e237c2e9899d00ee01cc93c8729015e0a7c10889c10e5a036c7a787af04c23c224e0c07700e6360c06b89c08e5318f446f899b0ba6267493c89bb133e1b644e58729047a369a394c07300ee49e43d7872d0e520b8c7a78f51053e198c10f86831309369e03980771b073c243d7825b1e49276628493fc939749e446f84c901260074020804b053e0b8c4e0c0771382272c725826521ad272e12d825f1cd92706863912504e239724ddc63d1336237c2e9899d09921e2428284c1098600ac00f84110b6201d4039927905460a7c05782ed05de024c1da8eed1dc63b743a389a78cce1a244c249a180e61bd411282ae933f278c3cd898c933b1e1c03a807700e61b8436e89d71af2237443d88a909ae167420a841f138a376c4d6492b93be1b74495499b8f2e1e7c4c8493980ee26ec90b89c2924f237c3c3807700e6272c36b86d3124e272411582af10322074945887b09ae105420f89a70aae01d403b851f0a5a167c4e04925841e094246fc07712721b4c37086d90dbe26744cf892511be1af44d048df80e6237c40f8d82927324e4039899b0dc61b6c36a892913ae274c4ec8d8386020ab24ecc0771032232435e89d8927301cc49c93631b4e1b6c36a89df125a35e41158d8311bd369e9b18073133e2494368822b133a0abc6d38d78a6c71b74371899e927324e4a4b86d70dc64d8c4ce493980e608ac1578819119235e43cf8938a92f249436a892b26c735e431088d9117224f611493629273261c36a896c923f1d143ba463d8c7a525c4a0463d8da224f436c893b1af2237443d807700e61b6c49c84d70dba247c46f881f293618f4157549b8dba247c36c893b0da224f46bc88d9117218841138640a9331d143b954978f2e250a779c6911de552461728256a91f1a441139489850e4864a42c8bf10255206013801b04812ea606c8ba8a8ff0d9c12a547d841e0952a3dc6290da6195aa3ac753070151c63dc8068a8df0c841db83b4a8db34040b054658a0e0bbc3658712a88b14240f285f8a69f013c092503d883e4bba168c2d1269e40f2a1fc5c50ab150ee070861891df50ec4774c3781be0c4a56fc2b311d9236ea1d8eab11b63ac2511cadf186e041c511543ba90251baa07cc51083631a22d7c0fd0b5d4f66242860d0a39351e06b8d46a78f0acc3289337842208fa991c52d0b694bd60ef8dde9207032427b8902a5631d5427086338c6600b2951c4030996129a93cc21724f148ce1b58d7082db50fc132816ca3e714142d885f893eb0ef4a0749eb872e1dda31ac6d50c6a12cc36749e593ea279411489ea93eb089411389f4a30f172478bc3c128ed3ba6030837906e64adc3aa841100591c460f083ea8e1f1c3c05e87109d4b187c90c86ed23e538163a187490e9e4adc67fc2e504a532ce97a8170973f0b6406a872524652d36026808e80ab01d402e856703964cdc9fd403d80c200f402a8b4d08e611bc8164b4d80c2017c713846b1c4926de2e781ba9227064c48949b38a4615224d2c03719fd268e2ca85f492cb16c40c149638382) (ReplayFast.packedGroup 6 0x4a362e386128d7f304424d93cb251a1e6c3d08ca719262914291810710ea3304311875f0d7e236444788cd0a960c642c28b7118964fde3b49284a51b4c94290928d182a30042ee8599114e235443a93ef8d82303a946c7991442302c083928ca797271409d8578a6cf1dfc9119314a65b009c01482a5017a131a6bec0b9017635f26e6c2ed1b994a3e04683c10b9e1e3448086b1251e02f414684c727964a6600f8240a51f0a9400e802b0896269a776d29919d931f6311875918f9240e0b48d73251e0e82480d3f70e5d21862a687e7912623123f1c7e3017a0b8c77647e3a7de1ab49da84c9054e0a9400e80270056087c1088125098e196c05880bb0a0e136426d80710e660ad43c683e90fce2094430932d26ce1f4c3f18901006e240a9f7d3ef054a02f426394118822102432a53ff8d564fbc1528f0f85c63c3a9f7c21f0422195a9ebc5230c461d6436088d911ba2334454831727ae35ca9ecc1db01ea060a946d217251a48129ebc16328014e163508627278948062ee92009907293c6418cd3270a2e04083824b1f0d4f1e3b38576a78b1d9434053bb984a1bb460f53b98efe1d54a00876907d5480622a9200a75f20b419e539f871e0e2c59f4ab1958a0f3c558508ba2de422c3039172a7331dfc3b286890eaa0c9c51c53858452333a9b1c6eb0de62c3268cc02d065e2c0e29b8754938b1d9c3ba85790aee1d4c90f8d19280123be31089c52751236e47788da8a07140c57ac621138a18fa281caf516122c0c55b85230c461d643798502a453141c399439f8efa1704914839ea64351b40af52a3a5461e6c3d08cbea54730743cc8c0ca4df2e643cc8b8ea24b0e846e9d299273527166e986be873f39d41cf89c51b4336845f8879717dd36863cd879f190931f677186c098e731cc3cd87a118f931ce5f3879917e12fb65f1879b18e51e46641879b17d90e7e1cf8e75276a17042da853b0e9e1d1428f8de1095a12c43be849b25464c844e28e0526c63d4489282110cb6105421a8689054e1e34937879b0f2e2f4c5cb8bfd1b4230842c2831b0f22513a937d397270a1e7c5ea8c2324de49129c2cbc118aa3354937c31b24de188c3af9384a72f2ffc3cf8c9c8d83188c37986c0a6c70a9c3c693630f3e1e6c5e08c9d19a20c6c344862119aa1afc3af8ee2a6c74d8c3cb8b9717fa306c18d875b0c42233446c86bea6c730749228bff0c420c6c35f868911b2308c3af88cc9e9f4d8c3cf87a11e9d4d8e9b187990f2e304a9b1cc290f3a3052992cbff0f322fd2990ce4b138b170425684b10efa1e3415a82c113894c567888b010f362b3a6d0cb9717a633b46d0926ea62310749374aff8f3e1e8457f52f7959e1e7456b52a39cea170425684b10efa1e3416082b5138a493e927879b273d493e9dc8c24982330448f9c79b275d44961528f55816a00b2608cf551821271677684ed0e662714177844b003a0a92886c38926e9411602984ec9eab1e646134f5188823c2611b865a9e071ab421a8492873f0e7c2e086129dc7233446c4e4b9c9639763cb879f15b1392e589879b15ad37b6177873298f7074c05f439f9c9637b40b185c1095a1df424d8e751dc63c2472e8f031eaa1e3415a839f1dda411487683a1108e2124425882d11aa1ff463d86bd1ea131ee18d8a4318f63314609810707960cdc0ca83fb1f4d43b65d9879b171d4116661879b18210e7e5608acf15fa126c58083cb073e212446a86bd1dda2bfa65eccbf0f2e32f27aacf090efa17043c682b50b8212b425884ed089627147a787971ea31e7c60a4f4f998a1e6c6094f4d80b2493a79ec1ed0329392e73a8f091c953c963cc87a117e13c463d0879915b13c3e17787309e171e743cc87a118513c2600e801b054a02e40c04ee3815e02b415280270301392e2e084ad0efa3b8c3c682b51c953c0e07781249c97392c776c7330e6e0bbc772c69f0e313b8e6f685c109da1df43c682b5095a12c42258e4b138b271439986a728593a9610882409ceb1704736c77d1b0d37b62e08dec9c9738147254e5d85da4c540ee8021017d392e3cc879d0f421ccc6144e198efa1e32702c2ef0e2937b63be82c10f1937260e982068d1b1a346e44deb80ca4c8269ac0531a6934f60628d3c996b071465a4de7819e4f626d3c68d1d49015627f80549227034448949a5818a26923d5c0cf0f55367620d93969b33032c0f84d5d839e357269fc5011a7d23f606788fc9b0703a4a4e4d7f807238626b1ce75282d356613494109aaf072c9eb4d558b824e626a6c2031bd933ae280932493a7032467549cd85ce4c424e5c0371aa9168629485a0938b1b6c39b48f981a623e247ac05d11e923ce01788f284330864a3f49c380a64f1a4e0c4f1254526ee0ef91f2935b077c4b249a9877e379a165d3730595021601b8084934f173ca2c49a185d24fba4ccc3bf1bd524b63469218925707945d149298b864bda493c6d91afd203602c880c91c3030c47046c580ea01dc6ac8d57278a35349ff8d630e921d044d346c38efa1dfc0c380290ef6061405d84c703ba02a2341c6d31b3916be0ef85ae8c7b19d4702460f80824eea2cec7291351135631e807500ee01cc4cd84d50da21b5c369892d13ae08ac157881926b2267c4b3860f0b3a3b9436183b11ea21a0c79e459d8c1e1354368899b0da6275c31e807300ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa400f840f082210243978183024a1a2c159865b15121e6c9dc89c527321ac418b83ad153a23bc5e38bcf0a4231f254ecc0327ae305a544c18b098602f4262802901761a2c0c184090822103c0158507020e126c4e283e127321ac454489dd11de23645a294a717a92a266338c971996313c22a84191f7d2a067c38f970cce3e324cec0d9011d140e26b877f0a060e7c98a887ba4ae21ea281c18b09ae126c26184c5017a02ec2839229005600a4207841124ae1cbc3458183133a4e649dc86ab07c20c5c49c841f0a0521f6283872e90f7131c6b385c70c2e1e3400f8ba88b4f1a2c90c44d78b4e135c30547af870e1de2305c7af18e5135e2d386db0dba126c9af860b143a1b6c3c38ad510f621f426b8c6b0f362f7243ec6d9199e1e643d78cba90f71b74540460b8b4e1b7436d935f0936491454493f110fa08ac20f903d153a231443d88930c161e6c3cc87af142d182e36d87af0c162912a5bc6b10ef1525e523879b143121f62d386d90f0e21f29f8c5a727e21e6c3cc86db0f5e2f5a9f8c6db0f5e318c3d08be0953b041c73692ee9513169c922887527e22a2436e87870936525c3cc94b7117a23243608613153952de114903ca92f1b7454286dd0f0e1e84a5b4a898db61b7454787990f5e2a229f8c6d90dba2a943cc87af15354ebe00e8a38a6bf1e1c10e52458b4e1ebc98a4d9586322edc8864d0d86321d843d8497b8496115489147298cba195c2208d948b4f169c39485c10c2631ca405c319066918e69bb833c8b4f1ca42e084ad0b4e18e440588ed13fe185c4bd8d0c9e074fc439b48ed8776170425681790b6a1d3c3a988ed076a196c17684db053e06dc922802327413b963a888ec90171ca42e0861310153436355949b1a1a1cda4bdc0af01c21cdc772873290171dfc2d387290b82505c31c818b1e0612c424d931518221e3408386ab26be202c3cc897b292e14cc3b38de10eee0ea41c387550c5a189c0168c0f08821b0432e88d904424ebaa4bc79917961aac9928de30a421d6c2c28b370a960c6444588950f6220cca4b480ba6be1aac98a8107094a305435593251bc614849028b41112a224c18c87631066202ca4bc33b0c3a088432b535f8d564c54252879b0f42312c0838c931bc614842c2935f292d52d69af93749bc70e546f150538ece414a781c43509da4d0478146398e52170431c94b50c2627fea5e89ff142d52f63cd87a1148952ee310868b0d4a190451f88bd11921b02a5ac77f295b0eec3c65245810e08040db46398e5218e4922537b8ffa4dea922c5c10c26304231cc5a70e5252b42e0849b296a18e4a5d92450456184c083849b0d4e0cec18c8b410f322cdaa5dc79b0f4252dc11586130f421e6c3108107292e20bc46188d525de1ae420e86e7253e312a31cc621020e126ca5d924504561da4a5f882f1186235431c86408d4f188441788d50d721b9c46192ef083a52f43cc86c1181e1a9c5e554bfa7560cf2a5ecc150c4220bc41888c311261904902868b094a4c92922c77f07321e3492287990c2629eaa5dc49b0f361e84a5b8613297308ac310838f067a20bc46188d525de3bcc35c841d19821b9c3538c4aa96f184c55054b58b8221f2a59c6a50eed52c635294af872a1ddaa56c5c10c264c52353c6a70e5d52ae18c8389066952a618c838904560cd2a53c82d2219135e20f807b09ad23a631088c311aa23a2516c2f70dce1cca50eca4f0f362872507ca2d0f36283aa52c5bd0f194ef620793bc9e3f092c78f549b8d561cba43ec613254521de0e084bc89af041c26b887710fa223c3ff854d1b0a147c0b185b4a8ff00ac00f947ea4af02f4058949a933b2b9c3cd8ac692732b443cd8b0891d318fc31cc6390d7112de17b8732843b24e44ce859d24f223a41dd8179036e02f405d84b724ae16d40dc9281043a1d140a1815107020faaa51c07b055d29063cc8a40a943291c3cc8a3ca93f20cc19d549d96121e6457c47298b4e1ca4a4e84c100560a7c1718deca93b02f4a4dc30b245124e60138029127151fe20884091085513e32d86570d5a111a73ac04b01210e0e1af838326e939b646288c71066224c19d873d0a9918e6373868b0e5d169e2d3944f18e5169e73a8e6d07721dfc3c6944f0b4e16aca3f8c1109364c5495189dd11b22374447887b0c1618e4522879b142d18e643a810709364a8c4ee88d9105a0a4c31c83e1292e2cdc1c59374a92f1e6c8868b7087c30a4c147832728060f849dc4639882218e2305c7a10f3228845f08107083e153c30584d2a8ff1aac39b82b328db195c363872ea8b3189c34f8656a89f16f46c354178a7605fc2da53ff845248626cec5111b394f2e2de8612a78b1a949e24af5883e2bd29d2d1db23ae118c8e94e6d8b8639b2947cc0b242e2ffa900c7a10f3226426c3c77f1b0d3b8e05884c69afb1d8c77149038de64802480c0bb07d51f8e20485568d7f236445c93a4873f0e7c35f85cf078202343f18d7d265a06240db82031e9e4ffc94747e38b9e0f043bf878c8d7f1f8c6d087e30d7e126c72589010f3e1e5c6058a2112062e62480c9010f362e5c6048903143d24065288cb712062f023f1c6bf0fc62404345849b251a4d9e9519315182218844ee88d9117208a432046bf8d7e0ee43bf922318e51afe1dc877f0d7e1e342e38f4e8d7f0ee414793670d7e) (q (ReplayFast.packedGroup 6 0x1dfc99c8b0a843b170c0bc821d0b6d366e2e181790776366c2dc8aed19b94a3e40f88c6822f045c04581b8a4cf092ca47488f883a223a910c6230ec21ba47c9c24b0cd5378e28285f49acf4edc35c4c5b805614f2447c88f1bb531163479218980f08ac40548a58fce191a196c32d15ba316c1dd877f18223d3c63993830b860fcc2918de3240e12849529315114a4a947a786ab0db20eec6b38c44914b058c91088a5114e20b446a8875180e3e4c5b8520797ae1e6c6314de39bc63d3a353c3190a464d4a196cc5b18e64a9456e832d0f421e646088f4f138a2f8435384a11dca2f5492293250be6160c2ea920691db0bcc9f148438caa014c11d459d816217ea196c3bb02f2359c2e188ed15da510c6ee87530e8e0cb42dc8505098217ec00f8409036a15f40a1859d1085495e28485f4a48b1abc25252278a0a130a90bd2d710c5223e452888f13652ea618c82251751484618587369bbb37741da4f93863229045d44c45988a3e4c32b51dd86020c0c53d459d87762bb43bf81b7273a02c42ce837ca1f70fac94050f38a0a1302476c1790b8623b42db4db18db236c2852c21119053e5e36c94589f27014c9ef4ee58a4612842c484190a22152426988791121376e291859a836b06d40dc80d90125367600e802b088d35f6217865a9acf1d443168b0a99bb14142fd4cbba41642e43039210995b327c1da4ca99952477430690a49953180c30090a09947428c8ed860723bd327e196832f0059323e03b92e099070b8c14f4c7d8f3e2cda62fc4090981316e2e683bb0efe1e3436c8f4e98b31a8492648b98b9a22e2626c2250669311632a8ee50cb930be28f8556962314ac2ab4aed817207949404add8dbe23ba481c215047523b62e1821d0dbe23b2474c77f005a0cb495848c188121312281c52b278d0e7e1cf8afd0a0522e608d855e8a07140c60847e38dba361a2b8d3772431140e1cf8afd073e126c56e8aed09861314283802b003e103c208840913ba4f149e38a1d0fc61e1c397868b0d6209042b885030f3230bc46088b91942323462385dd083643ea45cc6c111b222e49ff450393ba1cbc35885711622140c48187a1188a503c64c88e919b9240e6318cc11926312c22a841b045243ca2b8c903192e313c2818cbf0b0e15c23f1cadd073e2bb43f184c4988b2f546ce8be092071e646228c8b1972240c64f45719956325c6658c4f16ee32fc2ea85290c460c642b84aed8db6172c62d84c70fc7103c3f14add873e14b42df8c4d0fc6130428389dd18fa2a72460cadd15f623045764c2f98b2317c4608c2e98fb1ac46dd8c6b8ef231960a9849698b7361c92b4c4d8db60e7c2df852d0b6a1dfc1d5878c988316fc6ed4c078f364fba5f6c43d0aad2c2e93383b4960b4a2c9474afd8b8a184a57ac48308fa11c48f04ae58bba322a460c75b0c421bcc36084550d1e2364460866895c304040cc4a9d8b7e14b42ab8dbb15131024527c051089129061128aa094771b64313869f0ca921ee5f0807b15091e4631c92ee8c1716fc29683e180a6013c2ae439f87c20e7c3c844d7a90a0a121cfc39f0c160f8426b877f0db621ec639439f8c161b6c1cf460b89ae130c283860b13bb1b64a4d460b89ae130c262840f082200a41f089dd0c16495a4eeca1d0a0e4f1405d80bd09361b746c38c730b924f1c0c193b917da0c5c4ee879b17ca2fac2948c7c93bb31dc63f8b5b0a5218846be89dc943b1dfc19387690ea9283e20e93a9270e2312353c6d90d4d0f8626b83e10db6131426186dd017a00ac14f49c5a7b6329a1f0c4d7138a1dfc43d89c5141e0f846c385c91439271626b8a3b0d4e0e7c4e284c29477135c50783e1153a28ec52088ef151128ee24d8a4f11de130c262850708221cbc9e286b114752a7626b8a0f09360e7c26184c50a0e00ac00f840f082210243978241278a1ac451d8a9d15c22b9457a90fb0bba175c9e38c8e95eb107c20e8c3295cb32ec6328c4d0bae4e2a570cb0515fa2b945858d9d15c12a766548ca318b632b46ce8c409477333c6618c6b19a636746294a0f89ae1dfc51d8a0f0b8e361c43d4a0f89ae28ec1f0877f0936130c283949b10f61cbc3458d870b92283c57a949694770f8426b849b153a23bc1cf94bd0d4e52843108c070dce1ae446c88dd111e22a451d8799142d2ea61c583349477291451d8ba9242e1ac42528a34980f5284310872f253e1a2c4f28641118a224c5d4879929752ea65228a3b144e148c2c4841d0a912a7626b849b0986141ca4d8a9c9623329c62e8c431b3a32c254ec72f0d164d9a4e2c507293523be3bf92268a072c045848ae7161e367457143e187c2140c26b877f182221ee92b887b09850f8626b839f0986141ca4d84d703160e7c2628029098602f405d8507003e04940c18411081e140c3bf92290e5e4ee44e283e1278a1ac415983170e8e4f8c477879b180e30645e88bfb183e148c2c285dd28a123be6418b108a0723bc26b85030d4f51fc92b84c68a072a744778503020e135c3bf849b17521e6c3cc887b254629ec11586a7067652fc18c8769166d2ea654e88ef0a06135c3bf818b0936495c263802b0052007c121812510f6041c9518ba904563e4c7c78605297230525d4ca850f422a8254ec8ef09ae2a2692b84c291df140c0c584d709360e7c26184c5017a02ec28392290056) (ReplayFast.packedGroup 6 0xd748cf5205a6ea424c90255618452191aaafc2290d1955762b687b0aab70f1c9d151a3a346199c8cd555987760ed2aabc6cb098155569b58068aaa710dc6d84ffb86ae0d547fd438180c601843a887430701554618d87b0aa9f39543338e7aaa9b37c4336554b863a0f1c1af48d791ae1aeaa5fc62700c652faa01c41509214f36177933f28050c7e120823f077a0c7c9e64da78eb2369a489c03712251eae27987aaaa0b174ca8254cf877e533aa94c5c70c353d463718f509b4b1b7c6d24d7f818e35fa6aac6d51aa9272e06289ca9bc316f46f054858b865212a87c6e12a5151ae1db950ea8b7016ca2d44e780b251aa272c4e70f0e1392aa4c1c12a0d551e23d803500d1352e3d5846f24ba239c00980051a95381e03a8e06aa8b546c08b5543917e191aaa0c107274d54fe1de878caa7b0144223553b85d24c32781cf030e5d54e63a2874701fd54de06b8092aa6b18ac2188654aa67542c2dc54cba99645f41fd90a29a8b170c6a25531979e1bcc5e8552fa5a21eeaa58c67f0ea93516a5885b91a8a077c05f552d8a5a14c40c4552b898a02a2a94c62d045e195aa93c1d3031154960a585788edf1dbc09e857ca89f18b4a275523805a05d4656552185a60c1c152411584720452a8fd46f03ae3772a8ec70905c61cca6f0c5e71bc1546e3bf83bb27e15466218852f0ab92c0e3b58b02a89f1b64a274201877e046410081baaa2f07941da4a61879e0f2c5305515878e2af2a42c17729094f3e3c693cf036d3cd68738f35055245c2a74c6290cae53a4a89c0530ca9274e01d89d2aa230844151550f86420d22a86c1dd031135b60138d6caa171024016544f803a00aca2755098256002c124550781ce04aaa82c4fb1a59540e06d94e4a82b50540545501881e12faa7fce7f22e2099489c52e1815a4b82a7ec52111e104561df811499bb33742dc54fb833e068c0b054f98ade381a9d6c31f275953de25d8682a9eb467c8e38793239505ce0b985b4822b48bca738114a9bf1db4a6f8754822b04541a44b1787962c5aa76c03100d1532615194ed0d053566a648e431ab24302a79c225050953c63b78b02a9df195c3a88346a9db1c2414e54eb822a00b2a74c62927be195aa73c323064a00b2a6fc32929bd525e03180b5292d53969fa8732a9c7078c0af54e1870e0582a69c5ed0c2d5326a6994c8a9bf0cac01654dd8e321cd2a6dd17f1d1e09948a454d985e6094aa6bd13921ce097c73f54d5967a1bcc59d54d384e2096c72a4e819d0245d4132913c83f706ec0dc81fb03115346046937ea99f04641a74b1d87960f3c58e54cda33e45c41fa9098a9970fbc1f89090a993447c6ac8e64a98f2e241e98b30a98b31542888c6ca5fb4bf4140827d04d6394aa61c0f101e61d52a60c6d70ef61e32a5fc6a129771d9434254b983b217eaa59d459223e09b473254af8ed252baa58c5c30b653bb69cd83cb1dd952a618d83191641529e1259270a9432e0c1e38bc0a93703dc2be549780c202cc1f4837aa90b14ec2da547f85d20c4aa2cc26704fe3952a28caaf07a62afaa07c6d707821dec9f8c5c90f194fbe171830ea7b74f6c3cd879715054f6e556879f15094f5e3748c22a78f522c19a53b98b92186a9dbc14f09214ea62838a48a73b148c2908bf2a7331e6c5434bd398aa1e6c5e9538b822e4ce62e4935aa51f4a3c15852e1816217f2884d109254f1e6c885c79f196d442660590fb8f2e302287ad2d512590df63b1837d29513b9601e896a9a3717342ac4bb784224a9a582cd1b066918ce3b587550c6318c43194b01805608fa39ec73d0b35233618c875d11992a8636d84ec94834efc28b4929a516376a35fc6bf0d751e4636d88ee8dcb1d94a59432d865a324a322c75d0ec6324a2f7d0930a990cb63cb8c90843b08ac9af4117865a4a8c1968645176e4a9410e811718223d3c1f993151b3608a42f785cd0f2117be9038f4f182231cc2228523083e128497788bd251616642e9839f083e128411e90f4843b4a945db8645065a0eec3bf8b010b9a1e34372821d1822481c1f985f3262a12841cf85ef0ed24a1411e89290f362a845208b05189524a65fa8c150452177488445ef87e617bc494879b0a522fd268dd37725dd2c1617f869921ae1cb48854b01a54a2edc322821d182231cc90383f30a461284a2189298c424c541f985ef0f362fd459b85dd125117be2f78c148c8b0cb41dd877f0f321e8432285cd0f1a2c04372821d18162f846088a8509424a9456c822b160a1e4651483870f212c163cc87a1150a2b641158c0b264a17cc2ea839f047a4422580c6450b9a0eec3bf8b008c8b1e843cc8bb718e6346c9528c0b17c22b646088f4f150a3b9420f84a10c4208ac5ea86451b362c1445e4d1b843a2ede1dd877f0b9e2c065768f4e843b045c10e4929a6ce346a2f7cca7154218845b88c93160208ac18c85290ec62edca55437d86322eda08bc929139e0eec29981790ece4b8419385ef0b8617c43bf837d21f602bc49485ef077614cc0bc876725c2170c08b84c10afa007c0da80932671045e2e18179077612c408b8c9ea6cf0c643b188cca6bf08a452f53538eca52c26cdc76725091e465888da9082a04043c84aed8db61e3210ec5c302f20eec6cd87450ea62c2c00e9279036a087457685fb1bba02c41ca809307024ce60a181b6a5c3))) (q (ReplayFast.packedGroup 6 0x128629484a0a99b532ca66562fa5da3f0a7e6d62d1f9a133c765562d89a2132c764562b838215ac097562989e61834235851cac4f039c98b561d80a611329aec0c326b9574e0248124ab17014409254b38996562aa0ec0cf090a14746bb8068a7e304cc07f4519a77e146297ec4bd09ce494e00984589ff70e1c7fd9146a45707fc30c503183fe1852740d2fd29663a027bcc1df0b4a06126c9c5231b261662731c3cb079e2c8270bd41d1cc6385c1328fa29cc748ac1338e0a84c3398c1308f792062398c1308f791c812c5e1e78b16a0c32d6c5d383c717e12eae5d58b63078e2ffa130ce6304e609e41308e52a063099c71f4f7d95c61e6c5624d238f36305a54ecf7d0da21dec39b872f1e1e1c1c3b987450ece4c3481890610f16186c92985fb015a077c2dc958f153a348ca3d50618f1a574c2e29252a0631dec36896290f1a3c3c39787050ef21dcc3a295c30ece1da43a3961d0e0e174c49596270b7a4fc42fe81df2a2e58ac3cd8c51168a2e6c5138c43078e05a48189060ac572f545968bc5170a28345e483d3063a4e74948c169252158a67be86d10e5e1c1c7878737261a58743c5861b2c49589eb0e9625ac4a2f543d08c4aac4b1e6c3cc8bcaac47588439b561d8da21cdcb0e88db01be01c4023962308e2119c23691e6ac47588c8f584652415588e231846b23dd587646d961d23f61b4439b80df2c46587c8f2562388ee47fab0ec6d10e6e236cb0e962181be587e0238070ac3b2bd48f1961b88f247da9b7c4d90b4656ea9b4c01d0056112a7bed4290f5e00f26b3c62326d10b461688f7c894312846b38598a45709b413f8f98a0b71b8c91550498e8e1d443405031a0b619948244f67a6de3d9a777ceef206206447bb4f7984da09fc13c90be9de306447784ef79dee3de2b0cc5fb0b7a16e2b0bc68b0ef158560c781f0ab074cbc22d4ba18eca1dca47ac8f51742355a394c6df0e5151a6a348338a6cf1d0c3a3958291b31b7c32a46b98a5212849b388d90d71524e2e5843d29263692a05c2d32816347aad3c0290a7235acad385b2ac27287c3cb8a20ac2300b40bf8cac9e131b842218f08ac1f036c048560d8c5a08bc6d2560ba4b651ac02795eeac13184c3c3872eac0f039c0964af98452291a52dcaf9044e296a674c05319d2112a54dc229044a2a6a39dc73b06695816114937c905720ac41b5603819601a2b00d30f020e201465455ffa5e2226aafec0451d4936266c49568a5ab4b5431f55fba6a20212afcd2f110ad57de30f8d0ca8930324ab484cd2891541e0e69506abeb033caa354d383fe534aaf9d53b0e5d36b639b8dad0c3557c606f8496aabb00fcaae55ef852e0a6c11f4f938ec23e4aaf6d58d29221cc2af5d3b129e557a618c876104960e2c626866b2bcf22dc41455e5878234a2af1c22907160c649c855e1881e16b426355df9c9a11cc8804cdb803a336a191c323068d577637082351ce5576e3708656abb311ec8c24bed8b962fb2a9dc5092a75545e0ef9516a257092c18e835e9cc744ac7318e50a25744ac132825f21bd44ae86782712255575e1818a90abab083c6b2476f8a561dbaae9c77d0b7e1e32ae8c5bd0b92060aa9bc0412a6d573e15c830cab9b505420480a8a4db01442ab4897a4da148444b439b87a60c741cd55cb8e565192ae4c6df0cb93b760c9818d1db9552e1a487850ea940fe6118b9307a62cea81bc1c301a61f5a7c2c7610496552a7bfc5cb0abd3bd620d863e9dc33b840c8818d1de93b867708193206d3de67bc8ec69ed33da475e4f7d9d9a3dcc0c78f829edb3db40c78f7c9ef33dfc0c78f6e9ed33da40c78f789eeb3e14768818f1ee92ade0c98191207d299eae48ab7044a299aae4c229044e294a481c045120533ee0628193010a33ec0fc55c7806601a2ae2c2f50e29570e12b825306de4adaae0c0eb0255085610a8d64ab7f11cc89455bd8a0a16c49f355bb8a0a4f9aadcc2170cf2094aadbc595030556d62068448ab67201c0fb4d159a2a057aad8c2dd049156be2b5858aab5b00bc0345555aaaa07daad5c0f90281568e00d95a2ab530c741ce55a783be0602ad2c1931495568e0148448866300ac014833109c156860f492389fbf3f8c1aa8fdea2834504899835d233545061ad83572281217e42f87caab3f0114120823b2b3b1b8432a4ce7871a0e2c5674ca981a6339a651cca91945566e500824b147d566631386a10cad565e10b959585d60942ac9c2e9282615fa683c46b1a0d104620885b90b6a1964ac0c40921e51eb61b0958100b21eb2ac8c7890e6d563e25a8d6aab1b0bcc12b43f7820e4dd2121c05307ee090aac5c4f10a3156263b38776ab0f539c0168111069156161db834ca84f0e4ca135583868e1e2432b44118e9e16d42dc841121e556061af8361039a04aaabfc505097d22be2f0816f25a222baabec5370af955ee029950aaaf31e6c5e15577aaee0e2c1c78b40aaef2b641c68abcaaeb074c0c041e781aa079aab9c1a3030555c695b8254aa5f00c4074818d019605bca978068aadf073c2b49506aadb13fc9fd556b89e615ac9fd556989f2101422c556781d206fc0b742a185420a7410f86ce9b33180c0e28d98aacb03d44d647db80621f6a657c1cf195d557620084650a8e108a406c0851ab62032702c6cb1c0919c6338955d06c14c8e2df9322aac7) (q (ReplayFast.packedGroup 6 0x115e20084f311064cbc302845a83cf3b2c69d8ec508020d441788d3f01be04b475c81c100be209c2318ec908b6219c92e812f262615bc96983c906163b3c0ef85051b0104b60968ed11d96115c763412d81ba3b1c0968ed303ce3afcb30c2e927d14dc606e8d3899c70fd40fb4011839a01641ae800d266a4d949b8801104990036005800d19c5597e178965dac923af2b2dc1c103863ad41ba8ec2acb31c94765565785e233f401380fb2cae1d54a78876b04b1595e01382f10cfa094a6cfc4f51b3d58660f286cb2c3217f2b2ac6b505495426441887f261e5422b29c8271d8d594632f86650e2e1cac768562d80be037c05f55b9aaca16c46a883bb259d538603280e129c151160e182d9049149ee76584f31d8d49a613a825f1d820db475e4b9f89c249ea439c0d508c60174278807711064cd4a5993af0e4a3b42413d64701a607a4202805d09e201dc02f8b9f1d7e4ebc413887311064cd40de81c3038a07040df8ec31d9e3ad475b92692c523b32934c4f10e361c8c7698cf524d21ad4255859527b24b3ca2292ed877635425cfc0d3080a13c402f80df1a764bb45cf8ecf2b72070c0e081bf1d863ad475b8ecd19ea341c7698883265e55a422d85610cce49841ba8ebcab7334ec76280df01a6101402e84f100ee56e422d932f11064cd4a5982d5280d56e669d92ed01be3b34069840500ba13c403b8d07110221fc438824909520b5437b93e91da52e7e69d92ed01a613c4303851711064cbc5cf4827a65e55a4adc88271d9d56e62788405265e116cab4856100be56e40e181c1037e3b0c75a8eb724c20dd475e86671da633d41d892beab734ebc02e807709e2034c124887f080a4cbc22d865f01a613c47668d072c524bb438d8723091a587c76993fd815e02c438b53af85aa0b5c16d8ebd2b723b4a62bc45b0cca3b425cfd569104f159c766449d81ba09c46f941e783ce3af4131849c83cf04b47698679269904b641381491d6a04b475f96491d7a3b3428080dd1a723b1423293fb10ce4cbc92e888303ce21a61a8959683cf017c09781bd039a073c7618ecf05e202fc76585052c5a079a096c8270a0234ec7628ecd08ca4fec4338869265e4974408888302aa3b045cf8ebd05be199c1ad824d002204b25cfcd3b1d8a03745cf835129221aa49d74b9f81ba04bc0de8099039e50f4767850507923b24765871b2965238e02f8d1e904f315c34ec56b1d99115e76684571d8a100434e80451d7609dc24ec1551d81115e06e964700be13cc02e80470d3a003c2028ec927fa209c28388e30cca115c75e82f3017e06f40ec81d71d9e3b0c3008b9f1d7e1274a0dc7eb11421642471d64709e6238a9fec0472c8e13cc769866127fa238e471845ca7fb0c1475f81551d821a74009886724ba09ac13b81491d7a3aec75a92c10ad622ee1a8812c8d3b591c9fe8ed3060a1984932871d1d7e21a40aa88bb1d8209ac13b869d1d7a3aec31d92c1041e0c7a9fed64709e6209c22c88e38ad6315a413c0dd2c8e017c2798867265e497444188e3093a3afc4138886893b037402f815505d254ec4e68ec1017e12747678ec303a63ad49698357195d238e433889f2c8e142476785670c021642443c0d50e4a1472413c6011d9e07649fe45db910e3af406a886f10fe238c997850108de14742ed86058cbe4d322edc46f0a022394a0d845d0c0a3b242ed88271d9d4ebe9d78070ac9f249475d564d852e0e7caf0c5052bc1592e1a88d711d6d5926765888785be199c28080d50e4609946f982631d8205547668eb92c5211ac4418887265e234c22d845d0dfe0ffc20286050ace1ad47648ecf0a0a214c260564788d63b3269fc4f31d9534d606a8eca98af052475a49b789ee3b2a429c1bd03d207040df8eb51d6e03d42d8956503120eec4db482789e6209c471886f265e21fc22d81e707fe100426488531d89209e16d872301aa13cc37f86b518ae116c99788830a3a17fc4dd8eb70392071c76188271d69315e0de83ff24aa16c475b81c9038e3b0c75a82f106ea0faa429c3051da256ec2d885ad1d6e34d40e481c71d763b0c75a882704b63af2413c3752b2d181600782db0e460354279805d0fae315c44488530a3a181437f88238cbe199c410d34d1d79181626484051d920ffc35a90f30c0a3b3a182c2db0e460354279805d08da09fc13e826704e637cc7608ebd1d7605549808eb91d86070c182926507fe003c20287d7173e315c76488530c0e132469f8ecf0d6a43ca182c8211046099c75e872301aa0b6c18282a710d2234c69f86b524f1208e13f827d04ce09cc6f98ec11d7a3aec0aa93011d720fd476148218cc211b416d872301aa13cc4118821104e4cbc437888924ca117469f870303ce14741ff84050bb21ad42648ec921e63b3ab22c87f01a63b34b14871b186d590e766846b1d9559060a68df308e63b32919d641037e070c75b92331d8559060a58eb8ac7f21ac75d814d04ba3b02b1ec14d1d81368e6d193a28ce719dc339563b8ab24a6c6ef5639ac723a5423791e6ac73118c2348ea6a0ff1834300907eac6f41c430690d8ac6b023c276503fa07e2eec1e38b7cac672ddc60e83c717692c965918b3907a62e42591c3cf07962c8a537d03f079e0f2c5924a6194c2298c53683d3150929865308a6b078e29bab18cb3707a62e3a0b9c5c302e5) (ReplayFast.packedGroup 6 0x3b4c76380a1013e029c072813919fa0d4419581e70cbe19e433e870d05be3b44a7880f90a763ad42fe8ecf195e1fac9f6967508da3b2a0f3c09f05aa028e01382528137028404f82d5004e1b9c16d8ebf0136094c31786d12b9d026e04f82d5004e094405086cd05b63afc1708ec30dce3b1c04f80a70146026c16a80e5004e0d441ba83771d6a094c32f868106f2079c6f943799a9e4c4c762925d13861efc7658ebb08de571a098c02704a1028604f82d5004e094476380290042006c04f80a11da64ed464f82e11d860ec41ba80ff0a760e8c16d8ebf24f20acc1a682d502623b24263964d282504c601480210036027c0508ed3276a327c1708ec307620dd407f85370a76009c90e8eb506a23adc16d8ebf24f20ae405180e509360de476785f31f963b2c37b869d0f5204c237bc46108c649ac76243798b2e15bc6ae86f7190d028604f82d501ca009c05085090a0e3b2c7638ecf1d921c5412c83512c8e0de475a856f195e1ea692f956886f3009c04f82d50e2a096467e80f501f20de41ba93cc8e2b028476385071d9210142848ecf1d96027c05380e50052006c0108cfd0cbe19e4768846d08b6218c96887150732327c6ab82df01fa3ada38ac2d5263d028616a8027054a0b54010809f0052006c0138cfd193e028412982df8cfa52c2050c02907320b54072813901f214ec07e85371d6a131c75b8ec90e32197c76388f50bfa3b3a04fc2d50042009c09c8ebd05be0b5c7698ebf013e028414f8d810e29028675e82dd1d8602841d880290042006c64f809f05be3b4c013813919fa1b243d48ecf0fe214dc68c857501fd1fc6b0c853b0bf91ea675e82df1da61b2c76486b505ba3b0c05083b11d6e0e6405380e50b2e355c3fa81fd041712ac2028ec681433af409c82dd26063b0a04fcebd05ba3b0c16a813907d20b7c76985071d923b1c20285091d9e008476582d71d7e0b7476180a70142027c072802900360e6464f83b107463adc2cb8d570fe21fd499781fd0956270435a8ec515be3aec10587a9006637cc69d964718ad4d1e76281a91d8e124402e8567025a4fec75c932f038a4cd26cfc1c51b3d18160e693472ce61ee497893052626004c763860511c959ce0d48d059a0a01a29a3c1cd000e001401993131d761fac9a393ed0cbe598e4728ec688af13dc170933480ab181c0e28ec709e6118402a86671d7a3b34b3c84570dda23e202ac607038a07a42e98ec7080213cc23081a90272116c433932f1166220c47c871d1da23b3430c85672cf2178437887930b2a4ccc02a8ec3136a3adc2bc83b1259d124e09c85050926208e02f80df1a3d124e2498ed31d8e3b146f9882309e606a46a744938a0a3b1c762813905d258b4249872b02721414174962d1be613cc0d494650cbe353a999c1a900ba04b469d8eb91d8a07142319332a7d3139c22c526982720b5416d962d1d7d34162428ecc8353033c06981a8827304e476348f78d961c6209fc069000e116a09cc139027d06f62318d04827f3b2c09f8eb503aa3ae40f18ecf0c0e3b3430c846b0ace04ec61e41399d9613cc09f8eb503b63adc03a81bd02723af402d81d51d72034c0f08ec305ba4cd499781e31d9e02ec05c84611b3e1c6c766856708ba33ac32f87171da504fe7668ecb09e604e475e856b027e3ae409681d303ae37cc75b8ec3019e23da09fcecb037a034c306813f0fd64c3c44488050b0258a209fc1391d7a58ac09f9268a5a74cfc152526986ba3b0a127c7870e6d06a675c812d1be504fe0de81e103ba079475a92d303523b3a09cc13f02723ad209fd597049e04fa428c7eb27da1172127c24f0cbe214433c8ed31d8e02b469c8ec506a204b475c8ecb0a02100406984632cee116c761886703ba079492e92d3195e3b3a428c351024e04b475c8ed12cca3afc7668ec71d961c94428424f825a3ae405680b92652095c75d8351049e3b441398ebf07923b3438d9662849f04b475c8d391d9a3b147638ecb2c56497cab5413fa69a59cc7688df30cbe19e433d8ed31d8e14049f48eb503aa3ae40658d4f1d8a565c0598cfd049e49a41b9813f173e3aea9f4cdf32b2e59ec76781e503b24fa475c567b9d8e15bc0de8351025e49743d58ecaace737cc05c8279050209fc75d8ec11d7e24941b68eb52ce63ae41599286827304e4acb56798ace55b42f288b310cd59d62b7845ca7d321a4b398ed11be6032c76196751d7609c475f93e91da659dc76353e9815a02e49f45677837a0b8428096770ade3b3c0ef8eb725a601d498b567789ce3d3422fc00f0c0a117ab3ad6731da237cc06580b9041e24949948ec70cbe19e476985011a9e3b140298651063d59ce6f980cb017259d413c8ebb124a4d1c1a8865f1d8e11d4b398ecf03be3adc55587eb24ba4fb43df8069000e239476556759be609fc75f5673819615bc27f8d4b1d9559c61a88250acdf3ad42b78ecf049e0bc40f283eaacdb07840a0566b86d20a0476056698d3a3ad2b33c5051d9d599675a80df05ca0d441898ecd0e3604b475c96639d963b1c428c0d32c5658a444487ea87bf3b2c69d8ec506f20dcc67e863d0eaa0db4760812d1d720dd476183f12cb60d44069934d07be118c76343df8cbe19e47638ed300ba13cc20082e108b6219c9978851266a0f7c1ee80750f260e6475b85af1d9d12a627884030951)))) (q (q (ReplayFast.packedGroup 6 0x5fc75f813906f23b4c27a85d302fe3afc69d8ec503fa06a41ba8561025a3ae4763846308021164433932f1166220c2f2851d00aa1bb437893330c32264a1bcc50705d258b21bac12d1d7249ec7668ec71d9607f4235817f1d7e34ec762840106ea3b3c30c8567136a116461e92f1268e0b54b224375801a04e40a08ecb025a3b1c75c88271d9205fc75f83df1d7a34ec249963e86d73ae409c81c5037e3b3c75b85052b7216c42fa417f9d8e05fcb1e41fd825a3ae43068ecc82ff04b475c88271d9207f4762848d02fe0daa0fec14d1d8207f41b5c2631d7907f69d7812d1d723b344138ec90802118c27981a904b23ad40fe826f1d7509660e0856b27d107f6006805f008a083c016840f19fa3ba4acb417f825a0e1c02f800d19fa09bc75d820f07fa011401680af081e2494774815a82e313cc2318bae81fb04b475c84f30a0e14247648ecf104e591c30388871da1028e1a8836d06d23ad43028ec2814300ccb018eb904e2038475f409f8c52196a04dc1c319c5005617282511d8e094c32f80151da626dc09f8d4e802b19e4b358ed0801b3b1c69f80a31da6027c75e800d1d9e008400a8eb9025a54ec6f982651d7d005605080a31da605c409f817f002a3ad404d80e510ed028e0068ecf014204fc0bf8ec7002a3ad404d80e50272028c75f8ecb01fa3ae40e08d4b1be658b42828ec900ee12f207ec0a1001a3b3c01080a31d7e027c75e812d261a37cc9e980fb84be0acc75d40a39d8e027cb2e40a182fe027c75e8ec7002a3ad404d813f05de3b4c33380111d860b9cb2f8ebe813f0bac0068ecf01423adc07e80fb002a3ad404d80e50042009c09c8cfd027e05fc0518ed305be05c42848259017e0d449b281cd1d86595c04f92e0814705fc7658ec7002a3ad4072802703fa37cc23780a30cbe1174433925d117609420fec0a11d6e03f476380150052006c010802719fa094412994df0cea3b44b3283051d7d05fe76380152cd1027e0bf83e8801b3b1c07280151d6a027c65787eb27da003475e81cf0ade026c09f845f26c9027e0068ebd06a2009caca400d802a3ad4006835d03fa3b0a006cec7013e3b4c33380151d6a073c2b7809b01ca04fc006936483fb0284b25409f813e3afc00a8eb5039e3b1c2b7809b01ca0ba409f84bd02e3028475b8029004e01dc0b88ec8813f005475a81cf1d8e15bc04d80e51a6a09946f9812d1d72027c76984bd004e01dc76481fd049b1b2c9f541fd81423adc76380151d6a03941cc83b11d860d7465783851aa505c628386cb054a05fc263413589fe53e2050c1351da6028475e80151d6a071c03a8ec70136039409f8ecb09e653e498b8ecf06a205c209ac0a11d7a3b1c126813501423af400a8eb505ce3b0c1ae813f03f904d609f8134849b592475f4135802a3ad40508ebd03fa0d74761813502720faa0fec24d1d8d04d67638501002a3ad40e38075013603941a8813f262d02860138135014234d467f8ebe8143058c09a836b004e02840fe436b9d8e00540108027027213bc28084ff1da63b3c1798259017e0cac07f853b0a6e4b8209ac13f026a3b4433c88691d8e3b4c126c50103fb005475a8075038e039404d9316826b3b1c69f801502c61a2c0fe82f3027e19f475a81c700ea3b1c02c809b01ca00a400d8021004e04e467e8b4724ba04d465793d51d9e158428485fd0a76537c12841fdaa724124340874f01fd05c61ae892b1d8504d6013967081430d4412a4015802a02841778ed28143005405082e31d7d028600a809f05d63af204fd6491d8d005676380210272027c05f80151d86028475e81351da6592475f962d1be609a4760836b19bd04d607b80f9013e33f40508ebd04163b4433980151d8604e438b83eb0e560dac75f82631d81027e09f809e82631e5c2f1409f81423af407a8eb7013e06fc75c812d1be609a49198ec0813f13bc05880151d86028475e805b01ea3adc03a809b19fa2d1c3ea93350fae1fcc469932f03fa027c76981311d8e3b2c333813508023b14b248ebf02e21ad4a0386fe82e303940148027054a0a7c1cc83a302e2165426286e309b21e3209ac4ef2c8e116a098c0f51d6e01d404d84ef01423af402d8b470fe61f5c0fe809f1da64cd49978ec91d8e199c202964308b5027e27780e5004e14242838ec71d9e3b242cb8d57080a027a00ac0a11d7a016c07a8eb700ea03dc04d8027078a072400a813f026213bc28485070fae3b1c7678ec903fa165c2028135095504c600a80a11d7a03e407b8cfd026219cc768820b8272099c1368ebf2c5a37ca098c01501ea0f1407b802704163b243658130841700541058ec7027e03d475b8075013607240508ebd00b603dc07c927b0fae07f42028719027233f435a84ab0b2a09343648754849b15d42fe420b802a04fc07a8eb700ea026c0e480a11d7a016c01480f701f249ec3eb81fd078a009c767824d1d92165c09886b50415093636581e7898e13042e085b4802b005409fc1a91d9504d635a8130802b3b4c0508ebd00b603d475b8075013607244db9335265e1f544088ec70cce04d47608355049a0974b248269002a3aec75f8df308b61184435413581423af4333805b01ea3adc03a809b03924cd43de932f029a590409f8df282630a94a00829e814304d4098409f89560e64b2a409b85aa009c04f82510136) (q (ReplayFast.packedGroup 6 0xdc60ef8de286df1d143a9837e86db58e423d8e9c86d71b4434195b50d9d0da608394190a9d0d9e15586f906690bae370865a84a31f74086420ba8f610420e8c1e50bf506a604780af24ea0a7a0bfc3bb0efe34a20abc6e329a103ee27a81d10491029e26d88c0814703bcab940a181a206a202ac0d31a2d0056026950a800b028402a800502b10036159830c800b001405380fb00aa37cc0708ebf05ae0b6475e8ec302ae09c40068eba800b49ec002400d81f602bc10782530eda02ac02a8df3001a33f41b483711d822e7c13d8ec5002a3afa002c0fb015601546f9800d19fa028c0028ebd02ae0da41b883771d8209ec13a8ebf1d76083c1b580151d89055e0508eb501f6030405780551be6094412b92c31d7609c475f80e11d963ae4763966f1a9504f61909584800b028c0508eb501f6030405880af00aa37cc02b82650416097c75f8ed11d7603847658eb9038204f412493350f724cbc0ab8007000a4c5c1259662827b028475a80fb01c23ae40e080752c9604f20abc0fb018201546828df28147028475a80fb018201546f980571d8607340518ebf1d96055c75e835d04da097c768817f1d75028e05180551be609c413282eb1d76083c75e4305815e0942175c0fb015e01546f9826504a23af20abd59701473b0c1758ebd060a0d9c7628ecb001a085c03b8ec901f602acabd8ebb00aa37cc05182711d7d028e05080fb00aa37cc07080a302ad0d9e182800b00060d440508eb5039a03ec06080551be63b2c23d92db00d10c160508eb5039a03ec06080af00aa37cc02b9335265e3b2c18283671d7e3b141388ebb26523b1c32f817086cf01546f980fb0156003467e83051d7e038c13d8ec106ce0dbc1b5849d1d750dae1078b9e860b01546f980a11d6a0d4430242eb86a2028475a8ec3039a03ec06080551be6015c12f826d04ca3aec7688ebf1d9605fe09e8249262e1ee40028d04827b03ec76580a11d6a030402a8df300164c4c4e1925d1d8a1efcaa341398c0e1792050c0a102fe3af2050cec701424bc409e8ecb0272158402a8df308de13cc675956908ba3b4c764865f0cca572c768417f81424bc476581390ac201546f9934d0cbe3b1c93d92e681433b3409c80fb00aa37cc09e817f1d7a4d343b587b91d960304055800d19fa121405095471d763b14960820f06e62e7a0bfc7b901f604f476580c100aa37cc136825f1da23aecaa389c31d8904f602a8df31d7e04f41328ebc827b04e409e8ebf01f602bc02a8df304e2593a09cc0551be6003409c814102fe3afc1758ebd06da09ec76042eb82fe0bac75f417f81f63b1c93d80b1015e05fc75e83050cce5944769430581f6030402a8df304be3aec6a7826d1d8a270c768417f81f601546f9800d027205041b694e11d8103ee07d817f1d7a0bae02a82651be50b7e2d2818282ff0bac0bf425980a619446728b9e82ff3b2c07d80551be605fc13f8ed082ff03ec02a8df3027233f476384f32696197c33c867b0cea3b4c16d872304e209ec75d8ec10bb64c04492836d0e061bfc76183671d6a1ad43c98755039a3b3c47e8ec90a0a16b452440fb81f63afa09fc2e3062503ee07d8139287a3af402a8df304be3aec096c2e3284103ee0968ed1017a4f4cb30831301f63af431e93c5269903ee02a80fb1be504b6096865f104204b43328ec6825b01546f9812d00c609b475e412d80aa37cc006813919fa09b413c82811d7a3aec760943d2582083c1b784ef06ce04fc5cf8ec51a9e3b1a07ed2b704a5015609c805f02fe3b4c182812d00aa3afc17482590e1602fa02acecb025a0c1432f8ec702fe3b4c02a8ed100be04e4279846d06d60bcc05f850701fa3b2444184052b0504b6182865f1d8e05fc76980551da204b475c805f001a33f405780df1d7e3b2c279846d06ea3af433f827304fa3aec7608045124a083c1b3965b005a0b7c5cf83ff081e3b1422d8ec9265e21ca1bac05506ea3b42182c0551da24d3475e830506eb02bc058820a860b3b1c02a8ed1269a3af4332817f1da604b475c805f02720c141b58ebf05d20de476580bf1d9213cc2368509080a3b3c22d923511f10dae75e805504ce3b42182c0551da21c6c12c96591d7d09660bf947f1da505fe02a8ed102fe1984763417f82fe3b2a0d4c2db266905fe766817f130a3b1c02a8ed108da1c740d4850100ba04b475c962911062224997845b08ba10142b085670ad63b247678eb506d6141493487d682ff3b1c02a8ed1060a3afc06f846d0e3a06a428086e7025a3ae409c8687287a3b34b148883265e116c22e84050ace599c76440559d8e04b475c817f1d6a3b2c0d480551d7e4ebc76681fd89e60704235856b03fa003c97e41fd88d6096202ac1fd00aa3b4a0fececb025a3ae409c83790709015669d8ec500aa0dd47638ecb1d9a11dc2b084f7035204b475c817f1d6a0704413840127d207f42bc40559a763b14765812d1d723b1c02a88271d9e124c76443759a763b140bf8eb51d9a0dd42b58ec686eb3b2c7668477025a3ae430684f7035205fc75a81c1187a1864763882708024fa40fecec90a0a49a20bfcecb06ea04b475c800d027233f40bf81c5038606fc7678ec31d6e15d476388271d92141442985b1097e06241d793c282ff04e40bf8ebf01be0f7c0fe8ecf0a0a238a1efc12d1d720e16b298ec883fb) (ReplayFast.packedGroup 6 0x30740b3c7971835005e3c580170c2504260b4954124fa32ba082c79715ad040e39e8804802f174c1b483c1077a0ee43c5861b03d2005c7f183de802f0ee4413878b0c3607a42e9836907820ef43c48a29070e05440a58155002e281c55f8b8d17122e9c0838523105220c494587fd112616640cd854d093601e42678fcb170d005e1de83c106d205943c5861b03d228a41c383b90bda0f940c285d30bfe1584082854f142a243c4fe89f1121a28446c98523020604241cd875d108e212c426882d107223344548907273644ac2cc8795044608a420386b7002d04160b394c717ca2b242c68d9302d2227c082905d1c621efc96e41678a862abc59a810702cd150e18e83d31b26150c08392911599364e7b58fb91eba383c6d8848528352e9e58a83f7157d257e24b8ee487bf28845cc8ad9181617c40b3c16903290596413878b0c36081430985eb0ba60ee41b483c107be06142b083bd07ca3f8c5148151029605549b9816502ce257c7b98e151ec63f3c6d8925d0f563f224afc79b1586282c0838ba682cf15844af879b191e0f1c0b34c8f957a28140838b5a92bf3dcc7dd854f07960f1c0b48b6882cb06140b2920712be27f45578b351662041c7c2495f87a6059e82f91db1d1640746d8925d0f56475a0b2c1851712281c4af8abf171a041c05f8f731c2a3d8c7e78d9305aa059c0b28c8ea40f302c56c8bf10be23e12685c54f1a151cf69878db08a9f153c39e8a208ff349acac5473d87a627f20cac1950ff21fdc416928b0e7a0cda7c2d419252d3786a8a8ac29b8b0314040457b878e56a22a7c3cb078e28121b4c3c107720da43b385331bc2179c2bd43698f160ee41de83c106d23e143b38c731e9e4c544ff8dc5020e366cb12922114520e1c9d3882f1062230c44992330a9e15342c487390ee6414c903868b08224a8a919d62508322f2c3cc8be0a4431e6c3d08c631fc6041c7a78767274e20bc3b9905310ea230c34592a311a633025e5cbd708322f2a8f9ca0d0b12285a6e2d26f0f361e845d94369894a0ee41de83c10f160da43528dc51e9d478618d838486d328a41c3878b1b8a47843b385331dd215f46a1958f23e64c549108bd5182a2fc45cc8a210b120da47a7841d20a64a8a910c68b0f3231cc7a78c1124de303c50b90530c46041c91092a2a3e74c543cd868b23e631cc7a787a1297a414c6608bb3020e32fc3119221845219028f0c78b1b8a366c7a74c3386da30ca7f1c387145115ee6a1857a9f0b14cc774c7671da736a445dc8bb14512c9659296329da30f2c9d14ecf8e8e1d343a992d29d9b044c08f802c9bc706fc6f14ecb837e54ba37cc0350df107f606981fc9d93034cb1444b18962569a763c38d1f0937ae1328dea9c5313e471444a9899612a2052c05f014906f627981bc976f0af45db4ec5818656b2702c5071c093b0e2b3956c9d830634ab3467d8db64a7a0d3c1a70cf919fe0ce867e9a1f1b4c6874ebf83b64b3a75ec3bb2a453aee36e9520843b0ccc10e4deb85ee37aa75cc6d12a3909f613e94589d6f118c7444eb58176081a739c0d91ad10dc62d883709be7013c9554de3818a58526d8c1c72b810b7e026840909b611220d2c1df01de069416f4d5d8b6249526abc2ef0d9635ea6aac74528e90db61b6963908e611ac2328e9286db0db46aa847f08ee3a6a6aad1e1090a3a421b6c36d23c5354ea2991b085e30bc412b4d4b8dba57926a2d2b90e8a4a123b1c6990ec6115430f824b0cd923be37188ee9a7f1d848954d358c5a195a675c6d919d5249620e889685e71d949c294091ce60bcc4924d298dea0ac268cc11f0872156a68bd443028134162e294431a0756ac680855899ff10a42ab4cfd8dc6361a67cc61f1f2533ae356873699cb187c347866899c71a54125915886db0db48fb454f820e153a194c753064e0ca40c09532995f041c0ca4a9d953a3c0a320c64126ee0cea2f8cbf1020e28820b9cd45097202fc2f88172960f08941138b06990f10d46d84c578d9e30f61778716975f57cc39b4adf9ada4d3a524c693244126de355899286770c6c19d49b58c7224b22b8c5710679264e36c8656924f4e64538491f872e28a247ec64d0d6523d61a388e38e8e1dd2469c61f082122ee0a3857c90ef1b54477409f8da6027a439c813050d21a618e88f090c7247c94d485f8076108c42f807e90a708ac45f92af0e761902413c395145120862e681bb03620eeca964811a18243841ae8fe28fe313cc6a547d7838207c239fc61f0ebe1cfa3eac31b278d06a636f809f1aaa084402582bd035119e633c958c8f5310d4ae4476d8302061c0ef85b28e2b036404a470d809a33e2385c0df0259029606e93a0813b162c44d889d25e2201422c80a5013a07c2381c4ff0c06159c22c95ff0b151bfe1e383d317a91be623f8d9926d6580a37bcca925b22efa366c0e90fb51b2627d92e48d3b0e2c317468181de060a33fc0ef03a6060a33ec0d90cf701240484675963a2cca31ec6d528b918be114840f06791816013801b047d17d694786408bb728b414244ef8db6488a26cc6ab0da2249c0298d0e89571dec6ec449d8e12340a249c6af26ce1dda22fc3bd29ce0d32208c41f0c7d103e9bb864287d314d42be43df8f16534a1d7c04f008a05721c2c22927210dfe102861886ef1b7439b43758a0a4c2a1b9c5d71921))) (q (ReplayFast.packedGroup 6 0x40724afc79713160e1c772805f0d62257a768c3b709dd3b3e296921e91db4d0c45e46858ea21d1c3a687530d0a23b48244e3185da3b3a70ac6df087a172ca4a4e0f886a23626fbc6af0ee5284630f86991421376e34892128cb31abc3b987430cb1371606e961f0abd365e3a187451b2d36b63558dca9b4b530c2a98df29b2718b410786569537010c0384a5b9536296a685cd0b1ecd35866b08191031e3e026b0c005031a3be268ec59720d1342e7778193031a3b6a657ccaf1e6603547904caf818e03248b74ca19e6e064c84d4c8fa17a18349074c79a15a47a2233c4672c3531d68f791ff08c6482a18fc20f008a0c7ca21830498031b6c3994b6587f2056a18fc31f2699003e97e800f27d12d560e081cd21410c7e18f8153218516b62d685052a012146428812a8d472ab417f8c28863f2d54247820f0d4651f402286af063d1a8e861820f16aa1a8c1cb8b64810313c42668517277e02025f3c0c901a63bea5e5d21d0ab92f061e98b96971b45f42b5917a8d47011410786a317192eee2b58569231504d603a8134976b2ed42b7856923ad2ed68ec856b23bd1f362b587cc8a030174280933097632ffc3cb8bfc975b14a45f24ba78d524d325d2c77d0eaa2e3e29d853900592e3618f959696cb011412086272b3d2d5624694af2b2d2d260e08ca8968745b42b58ffe964313cc27b84f123e92bfe3cd8c9c95f70ef41a44ae989ee1c8c28e4ae581e64d3a567c61b03b2184a560c5531fad28de9db861a942b4d3cac5865a8e7f08a4a4f873e9423230c43688cf0c86122c12f866c89bf137c6b44a0b88aa3bda504c6af2b11281e28395568f9b06f46b087cc940301d45a449f38ad236c2494cb4316da11545ae454f9a16153c50541658c3e08a40b2490795ca32fa466c35b202d225644a90b50c0232ea182c30500e122563018cba911f089c9af463d808e11322dbc6d10e6506d60b181b501ba075c10380a50972223a0dac1630b86037402f80a5097216dc2dc8cf50e9e18f436787890dae4cec0a781b4911f16f42f485b6908f497c6d846419c523474ab4461da7620a2a2fac2ff044e17d22d7c5af25ea3de42ac46098ace15a480d45e589d22d34271459b8f161e246d6458d84521a5c3ea44eb8a0e4f9a1b4c68f0c3e3bd20b2c6910c8504265f6874f1b4900ee1c78df6802f05943d08369002e0f043c583b914222be40b28847054e00ec6508bad146e31d41c79541105220d4763882716c900ee3c58af9007628245d28bb1020e209ca548b211fc60cdc4148835294e2eca01dc03b145e28fc291810883d720d476341098636209c50087611d8e20dc95788f12956187430f8221147a26dc2c6403b82d200ec63c882716aa2ba4aad403b82d2158429181071fc60424aa081eb105220c494593590ffa224c6b9859b1da236142a684fb099e00ec6e285e5115a1f0a0b2c8471422005c1b483c107721e2c3c48165171e300450b8c0f02d22be45f381070c82303492284eb1fc65502275c1070a4620a4418928b0ffa224c6b98d850a9a126c03c841509d62f2a0b2c3690782211c50883b90f16059450a8c05171a2be45f281070c12300c320c61f04521a44320460982ca0da425286ab119905960b2878b15f2005c6394165908e005c1e083bd0772223c4ff878b020e4a5c445889525161ffc0b28169256618246ed488f8f3a211c00b83c1077216243b38a290ee60e1c483888f170a1ac45cb4907a3e61ac450f488f82d20424aa08603125220a20b2c8271fc6281c0b28ba721264a5a423c017077a211c97b83bd108e005c57f4847802e0da41de83c10772223c48388470f4227ca423c3bd07820ee41b4888f120e005c42387a11581211e1de83c107720da44478907002e05a44234907959a27c40b48abe911f284400b8369077a0ee44478acf15f6241c5664afb8f422b3e5678ac115f6209c55a8af38af62ba681a8ec6911f366c00b8369077a0ee43c5905315f252744478acf15822ba4579488f8f422b345628ac90b12223a57cc52b1dd12ba657485230b3622ac426857b104e2ad255bc1df0309284600b890d90ea3d3a483c5d715b123363ce8c08908f1e84579483982b201c406f91908b1b1e7c5214543962e2e6a1fcc0dd07f90e7655b8efd031a3baa0cad0e722e2096c89c41658202281c55f81071b522e2200bc827002e0da41e083bd07721e2c2a18165165628a41c38b69140a2af40b4839d274e0654418937b0c290e760809373191d06562e98abd063628145b4816914520e1c9d3819510524d641fc839c82cb150c00b836907820ef40b283c70b1a27e457b81692b52211c41c8ec7161e1ade43a8e4a8b1b0f1c51483870d6e21d4829858d106e3b1c5268cb1199605a4b02458d878e4abc2c68af929551ade35b882d8f3e294235bc3c7063a28a41c384a50b1a20dc76392a702d2556c9be8847045220b419b954102024dcc63f86a11901163618e92af108a0cdcad4810102d24dcc35b41658a8628a4252801702ca0ef41dc8ac3119a414c2c648cd919a1ac42c648cd976a0e1c3458b9b045252ac4178815119e23345dd88750b1923363b0824b0c3e19b423982868e7b1e2c30946b798ee041c57b459987724c0a2c6c79f1781150e3cd8016880f00a400f812487bf07a430d40178f16005c9b994831451088e0828ad88337) (q (ReplayFast.packedGroup 6 0x3bbe2fe80bf040a25ca216c5cb087e15642ab842d1b0110fe2e5852f132a360421f855e9dcb17ec0ef85b88c2f574430b470d89c61c342744ecda4da1562127d43b049e184a6e9c7870c35352e36d928d175e54a258bc153093125ce2de861a91931e5c60e46338a6a18ca451cdd319d906de04685cf036d1bfe2e389728a87150c59685430dfe2e122a1c543078e2c5c5a2459f8a5202aa0f9cd4b0b9a07ca1ddc8a30b3d07ce1dd81f28d7722f446486ba973f26542ac433f867e2e7a75ec0af24853aee75d8ebd099a132c7964ebda34e13447984ebb9e6646ec26791a89d230cc42244e0d8b9a4d6a4afc52112bd04f60c186810c0a04f26f9c07b0be9376e9bb81649b6b089c77982ff118e205c6ed4da58d4a27aa00cc0191b492f2e00c8bca93b300644ec4ba580322e925c7c019171d363600c8df29b030064766459b8032166a194c019065105ce00c8172975f00645d7445f8032117a1bac01906e918c600c86308c670064319449d8032127200ac01900292e7e00c8b9e84b3006412c4d6f8032537a6b1c0191b19355600c95869a83006475e4d1f8032542a08ac019022933d600c94e6993f006464f4cad803232b2474c01911d11ca600c872898f700649584c5b80324e525dac01927412bce00c8d1e93c3006498649db80324b7a4e6c0191399275600c8d80939f00646b749af803233d24d5c01924a1265e00c922e817f006405f402d803200b24cac0192439262e0558bce92e71b8ca9f487799fa21dc9c5496b8a421d7c30f938892bf187c3af90f492af05a4579494ba8862cb22aec02718b506a62ae87450351157600c829b2b1e252c93a83ab088210bcb084049812e4e4c024855c92970ec4ac741a980321b4c4ad86291296255c0d4495b8776507a4abc44105360e9c5d246378eaa006431b45018cce14024a5c5c10f8924fe20f8bc4926b081c990483d8db6491a257c42d10790c1e00c812329d5055e00c808d12aa0c1c18485cf247a06e463d8157095e141425689351d7604f41cf4935804e0a4ca93492181c204fa48cce590cce3a42466c469229d204640888cd1fbe3f9239dc40108451a7611a86e129dd125611a82d2870346cc89c866723950ce618c833885974454757825f22c507e672f94371c9907ce2558116816f3e64706825f1f1102d60fc809903e502ce03d82b081571a44a1940638d22512a02fc5bf1b6900f612f8fee804b1dcc3a2943e804713cc22c4019804a0e5400c4021917e4abc39d893c803300941c3803d285224641c080190f3626ba00cc0190d5e017a00cc021004a00640118397048101865da901e80bf017c24a4021929602d405583130042018c02f826080431abc4a580b50156018c02f831300421a2c130402180be500c4ab894b01660094010806107021e7c4ea4061929602cc02f806102b204844908101126a0e043cf80b68043018402f802100320e5c0928158816f24fc4ed861f0d3902ce4ab802502a202cc055820712be36ec16580b712b5257e4a5891907021e7c4d5495b8bfa2bf24abd339139d2486354892092ab0f0404686e305a5246648c895512324ee44e749558406273a4a7c56f200d24664a5853f126a00941c080b30156018402f80210032253c1cb812502b2081c2ff895512ae0c0c48c8107127d255e29f8019004200941cb8125016a02ac189806300be008c1258e171c161abc13882411f0d255600c8021024a02d40558313004a0e1c01e806312aa092c7cc495592aa018c030805f04963fbc729912901ce00c42c8889b113e4c143df812b013201a24aac06300c2092c7f791230ad644a24a7c94b070228ac3cf89da9297017c4a3493580be24d44a3c6b1092d24d61c0879f12ad24c608c946a804b510c01248999dde438a012c381016a02cc3bc893507d600944a386a511320f3c49848999132018c9188994928f0e043cd83810f3e2782498c99711330e3401e4025816a02cc1f589350ef20e0405b80ab00c6017c4ad894b007a009435594bf0626251c4aa871728721bb444c912c804b24d44a583811262009400c844b00be0db2498c03d00c2017c0ae8121071e24c249ac3810ef21aa435880b501660fac4a38a291269251e031895713c2276c1e79230926b02d405983eb01560c4c1c0806300c224d44ad838d0606408249ac0b5016e1c5c05983eb01560c4c1c08061126a25544a786ed2872402c8c7856b232d24d61e7838d060645a2490c0b7016a018c3b28d408703248449a83811dca0e2ca218946924302d44b980ab06260e044b58ee500c62484134827b2b7e448a490cd551dfa02d44b980ab06260e044b58ee51316257c02f8d630ca208d449083011e4339a4a3c8e709ac7017c6b1825d1b4f098c7204d559dfa0e044b9895f131f1acc4c1c7650ee925fe1ab8ffc87033bf405a897301560c4c1c08f211306262c4af940d0d5e251c4bf824b1ac608846d3898e870325cc4af80b50156018c02f801900460e043bc86af062609046ac43818702251c1c589348703257c03180611aaa0e0450e94969e431aa477ec97312be02d4055806300be0c4c7404eef8cce43aa775c6dd2a7d25ce4af80b50166018c0308eeb1dca25ac51489731dde1d943b483eb1306251c22a8ef5a282406c1aa8ff49ddf257c3ba4eeba96e257e4af898e9dd309c47304edb976a) (ReplayFast.packedGroup 6 0xc560258314a3f7105496a503f8ec2092c348954d1de50d3681f961d06992f2e41b88bf00c50c8e12a947d0645017e02f8bcaa3d7115467151e584963c6a8bdc79f19a12e3e5c7802c9edb1e7460d4ee19dc23db40025179882a37928a8cf291c06099478d4bcdaa06023a5c7cb8f1799398e2848c5695eb2bd47319630a25b02e414f50618b864aea430c3cb079e2ca2208c41f10c210420d2d517034a37727d3d1790a8e3e9a63ac1d51a052ece3cb879f17a92eaea719320974b2c9420e8b1a87f7427c8bd83fb23352c6658c83d3079e2e1a58ccb1907962cba220c4412259282e2a7854308da282c5374b1da74a2c748e8846b239d2c76232847723a9240605e890088271d143a1841295eb2ecc60a83c716e111b62368baa8ceb007c01593bd174a1dec26142a38d960a8a236c67507a62c745c5446788ce2bd483091eb08d64792233cc7508ce479c23691e2a0c311dc23291fa979b12ec2094b1ba0c2531c1e583cf163521f6627879b179916ee36a924683cf16d42dd878710fa079a62ac79f0f3631528a6cb411fff1e5c59f47c58ef61f127e6c77d29493bc63748ef099bb33742da4123824608b41198ffe9d6f1e0c3be87810ef602a4ae69150937b403c8ce835d226d199633289bc9cb33adc72c826304ca39f423b8e789d6f3adc7e6847f090a460a7e6ce6f08ee39a275bd2691ce10b9617293e29d2f186c30c85ed2ba111f68a68df488f33a5c23c848908fa120c7494b0396063adc234847b23a92c0e8e88e8508de473a319cb030c6600b27e0d3e718ad382e7e6962f1f813826704825b1c153a5e23c8e9708fe11dc7554e979d2e12148f544878052112a240c5570f0e196a23cc487090211e423d8eb089033a9c240920a9ceb230405492fb258e39d28dcc6790e654536685825f1a413c86878914904be3a3a75bceb71d0d3a569188e948ccb2334131914d1e41198633086630cca46e2330d1330cc244fa72cce591cbe11fc8a74e59890a11dc72c51ef8da21cba74ad1b3291a39fa243d1ef23ce121c74a4ee99dd250d4727826521b53ba68948ee9219549be727910f08de440a936c051089549a6aec9190960319445805251a4a2397c2358e5aa4a311cc2429154a48753fc912d22504c609a473852259cc209ec8945011a44a490cab19010a4870d6c1aa901ca44b48948a252339cc2455c237915aa28f3fec8a3901306ba44ea466c8cd24652c06580844aa2a313b42614d499a9209948a8846922ad429615990a4a46b09ec13a8269217d48ce72f8e5908c6396a8a6c269119b233423d846f2299233646691549aa700c40178004901f032c0fb47ef904a1fbc231880e937b354c4de94551cf948c69188e7d08d639ea918c473290d222e45b888a9487290c3cb8a44937b26f42318e78a45f148464e5221817a4d5a452c41d114a4c4290fc8130515481e3be92069797524c21e85cb0dbe5464276804b1796583404780b1098e49da51bc5c5146e157a6b7d2730c6235ba5bdc6eb0de62dea157c221055d35f6983861a88bf0ef422f823513ea0d1c08e912c8ea31ce42a6445f846a1b8c1a6845f0ea235f222fc235069a117c3a88f508a831504478521d8c461bcc7c9493f883624fa907c3e50151481e370941e907b54a4983883ca3eb080ca94518f8dbe10d48c751f3819e01a28d3c60f1a760b4a8a0c5c52282157c24691a6a3d301ec78d51bb846a0ef44fa8347085610ec67a443fac1a10fc5f6437f86fe25cc97051a78b8a45046e2861aa31f491c9a08490975b4e745d6518b845a117a8a0d43f02c2057429881ff0281017e21e805ea25b10bc67a512b8d5a1ea287ac229101543ae67a8346952b0bfc54a50bd860229da4aac92112a93f7e92a839e9f975244ac687329dd7092c5694e318efa16f47754d9784ca45a2683c229044e2952574c29313290cbe1978fca95831b6c7ef495b8efe256a43bc5cf10ed055e1e0815691b30354574413989ea04e23f8c0d31a0d1ca606587f0875b0eb439447858d5e365a315c40b158112c62e084b0875b18ac46c432b875a38c20fdd33d00361b0c3c287830efe1df4020804303f50ca61958328a16f0164a8448af839622ba179c6a105e505ce2998172a16b0344a224055838a015209cc1c50271004616e8010a15b54b4b1d509385ca570a683c4f31a0d417e36994e8822b0454091504989c240fe028844ca0671d5427085532a792eb65d68be2a043099c8b8501f93be35e44eb4315858e0c5280dc15f1dba59b280bd49b0ea93da60a7861a9c2b1b7c70a4ef18dd6332a76ec16101da057a0f9c77f03e533fe2ac8cff1b011a761de869c82f70ee4014801b195a0a3c0bd80be94df29bc81f4d219ed23b74778903282470efc690834f024633d2805c0ad02813ffe1df830719ea0d220f0c1e503c215e27fec04f00592ee63718bb89fcb17b457e4fdf8b9613a27ebcd811b513f2e0bd93f09f3320a441a9270987f1e6c61f4f858f36306a7b9c3c1288d236621788d8892b1b8424a4f6b8b8a14243094f679eae41ac0c790b69ebb0c7ca044f31a1e60e7a796cf0f053d3bf62ea8cc096cb2d940ae4e158d1654d421e8e150caa18b46c04eb581623ad2768c77f1da1025e04b80e2847f00ac00f823e86df0dbc07e459d815a1672382c6d10e0a1cba122c7550f0615620f7c1ef0489)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a143e9877f241e007c014802b1a3e1fba3e9c01f0d0a1dfc1f385430fa51a163bf860f00e202c49628eb68c671a143194da598aa36924edc1e513b536966d28bd29b9f2f542e985dd27962f226d2c79717a936361258d5987122ea417f95ea9a571a4c180824b2bd62ea261fc3d31a7d2f1e61f8bc6990f1d946d249bb99be49f2305c7451b8516ae237860a89734aa425c449f893e24321bdc37b0b6d168e93795df090a11ac724449f8a5614b457e874528861d3c24f95970d1112e660d830114f908be6fc8dfd04b637ea0f3c6d92822079c2629343097d079e0f3844e841708dc117802c83cf082c98485a30416079c2d5859b13761b64a08941702fa265c1cf84b90c520b8cb1684971b9d182e6a980688b47082c0f385ab0b3626ec30585a3282e358ca2695532c42236cb1245a3a612082e36c946c83cf1b640f3865703ce1b642d18d2b0416141c9918c871b9d33ae0a68496990f3c3c16292f32c5a125a0f3c6d928221d3c31490f303cd168e36c9411289a014c656930884171df42d885ad0b46082c36c93830e5e0b146ab459b8db21cbc3638507289a4f9c2cd8fcc84db09b46438ea104ce396a643c27f04ca4562136d18d1cd609b48914a9d9776462246fd4db11be09fc136912091bf399c1338e568e6b378456c47318db21aac54e470981da13846c645b79a0e2b441128a7c89b315f42bc853324c50c9e1718c36836706cca6e43158eca1a843b943079b4e35620bfc77f064d04f6045821102fe0a74a888c8319d604f214ec2110da212ac1db829d261237b20bfc17f0d5a4cdc151c053008a12420bfc7870e6e57c4096408b842205fc15186db01164cdc64386ad0c52237a151c17f0d620a8c99b804500a612640bf42a382fe1b6435682a32a361c22151c17f0d5a13646878211060e4b4c98482a30e690c1e26c817f0d5a1b641088d0f0856014c924872f0e0e1cdc18a89cd03620c1c11d44d9822e54420bfc5b70db21aac38487912a8a05fc68784d9088e4a9495e45b78b6e08f2384c211053a4c24a8887090da21cc2869cc0f1bb71e6461145b79bb6084409692a5053a544438485b69bb702bc95292fe8077376c01d500984be096c73d8d3b22d9292652495e726e9400e348861f0cd905c6268923702e1400627884cb11f52f6694e945f1ad10c4698292f10ade13fc92983109697319c5a583cf17b1386e8c98bbb977640242b39002807b00f48008e1b04b648c42b58e1c9c3739242b58e1aa00305b413882652881391605c8e44807b4d942b58fe1007a387a747cc930f362fd25c6cb8d2001018630480609c8b02b418942c985920c3213cc27921e245fc1388e8e84f33914733827921a527be4f7830313d142f6743846b1d112a5654a90bd17f93916139827f1c8906962de81a50c3219fca8f5301817a504a8dcd491237127b612589ec989f313c9808c34a6ef099c7385291aaf230d2243c01b090d44b656792910c252c2e896818316154dae36f9222a6cf11cc2358e6ea6cb48c486a4a9586062a5266ec5c319b918ae31584908d1314243445355a26613fc89d52a985fe4aa2822c2b51ed540ee3fc90449ac3358481d8d6126aa3dc2770cee105a2119477b49cf939e0b4a9b1c557086236021d6d50f005a08dc1d6462d8dc218b4117865a9e131d3c7848994a6bf172408d843d0abd4d6e9e98af2a6af4aaca165291a5c24a424cec04b13390a8e15194c88abb173c36f93ce81fb094c2ae80fca6971bb46675347825a1cda9a1c6d10e0e1cba52bc229044e295a99ec38f1829284698884550ebe28423f3c1650fce4c4299dc79b19254cce9888a1194222242998c30305fe2972983c227260d48d6358877686f71e8452d436f8ed20dbc1bd4da79ca648d46d38e3e9ca709bc12e82751ca5311645f8c44941f14842c28a0e9ed73dac399532b8b96138a83fd07f22214a4699585e4864f0c9c6b75057a6c62b5229ac53500594116948815c8e3302e405d8718a027011c225408b8b9e022c8224e639cc61b3a259c4b300593f668098fd9039e415a809c1c70396404a994d2991b194c7e1148ad4a62718d4972529980564a626a0c29b1a814c362198a36a2834dcc8a045db8bb633e2985c4390abd4a3e00b83c2a0634a3c9e444a18bba12827f2c1ff0b8a3f945d59030a07f187c81f4cf98d2233e28c5c01d231543d61c590f49bef0e2487a4495877a1252257c52f095d1e163c28df683531dec0d44d9f81a6367a7aec48d1eb937160a78dc4912b174c44a482b863620ac69f530784522972981d37728ad4c0620f841b18754bf620f8646a5f7054c2af52f785e2098210ec21d15c512e625c839ea5cf4b84a1d408181920202972c29b005917c62f88ad8a5bf1e2c30d52dd82da48c472452db8cb6123432b52d9824a058296ac52d0b7e4b5250ad4c314294b568568cdca5a710ec2158d40a40f0f0490352cf8a4617be08385ef07ed34a6694882ea58346cc95dc46d0a8611545374b19963231b295cc78b05a54ace2048682a5631ccc955c1ff040a127294bc16102ba07540a05291ac3e03740ad528f8cf602bc152527d85ce0c4a31bc77b0c6d49ee1369128a4ef0c0486d5275829e125a939c0bb098149c638a861aa4d3055430d523182da396c12d8e6aa417044408e802c8d771aec9b6413d86420edc585912d0279) (q (ReplayFast.packedGroup 6 0x1bbc37881712262093c44188b10a2e178c26484258b2a4f9a127c8ef049d09f672a908100e644dc47780550f723b120dcc07300ba44dc47782db0e4623646cf888321021ef406e81b8811344cc02e913b11de44dc06d80d9223e4204044913500ee09f489f82db0e46367a13ed135080a036c88f80d71caa44dc47786e704fa19dc898427d806a40042658883110209f4138885b10e2109435d84a88cef013406d80d7060e0af499b86511d01022606d911f226e13d447780c10162022428b851d110e2364264871b227a44fc33ac6c7140e519433b867491cb001cb01408981b2420406b8e55226e23bc0608883265e255406d911f01ae395489b80b105b644fc365808909820ffca1788e48113036c88f82db227e035c0448d57060d25961088ffc92af063c823495580ae220c43f87bd00aa000c03440fb9caa00bc02b8073226e13d447780c1015e13340408517054e21fc1838a0101f64bfc82383b1225d23be89b862da27211ac899455d9f36135e1d69134885f064c688954886571b2c19595e10ce64fd21d6c18b031e411c077896483df26b482341b99d8a39520dbc87f1002033430681f70606379a0bbc4d71de505d6316950f0d5e36720abc23d061a437a087c0a903de510c961408d87820234087923d036e03bc477905b240e1574a8680bb1d6d043e2e783c10f8a02342e783c10dc2269c9bf842f021e06e40ab820b02ea05dc996415782ae2552087c9a7085e043c1d686ab134e10bc087820b12a91d46aa0882926b20e8238ac523020e365235cc3011752089469445a391261d4211cc6190d72052407e85a30d72184c11c8afd0ef21dd433b93fd07fa1d0c2e385c90f0e1c5235cc5a30ef21dd433b80fd15fa184c2e38a292856255c43286b892af18640ea814124d60db46d246b98b461de43ba86770e8608e430985c70b921e1c57e80fd0d721c56359903b0cb51ae62d18a290ef2184c2e38afd0e2a0db435c8bc68e2b194422246b981fa168ca15861917a61c543cf86b88e2b075c5d146b9965a373c8a345a38c3203f430987870f1617242e3815512ae510c179870f141a2684177958d2a4a052c35c836d1ce6194416992330b451ae607e86130f0e510c30c85c902aa255c179870f1c0a48ac1f5814b02a208e4506958d2a4a26842e38afd178e01842a182970e2a48cc3288c550d71283631486130f0e0bcc2de85c70f162bf430c88db0ee612946878bc70e8e49ac7e0814b017657444808ddd141d255e07e86130b8e2bf4222836d17a617242de8239070e510c3cb8b451886289c61d8ae3189e4b3a2d1c5a324622a549b38ee88d732f0c5628bc52326283211cc6190c2608e43c5898b01fa369446d86b30d720db41c3865111e91ae607e86190c2636943c5898b072e3a5211cc7651b8503f630c86130f1603f411c920f10ea490435c83e50a86255c1c3877514521d1c5e38349028601824abc6b90a8617242de895717922f545068bcf170a2cb40b48c3f206a56a24abc5c912ae1e6c51349578b7a1ae43cd8b45188631444ab8b9a8d731e2c19081a5254108e607e86130f162bf4946861908c208e435c898b87f2053c0aa834e8473118407e86130f161e1c30c823913161aac46d498b81ba587c0aa8dc6914b37ec85e423981fa118457e861907f208d411c88db16020db235cc461093b11141b642f5a2b646441328ea6849f1ef476240fda41e184c2e48afd251a186437380fd04420fe4452824f0d161aac24e8a230d760bd435c92ab18711ae608392ab1449127690780fd0c324a3457e861307f2229412785c90d722b6c24e8c2a914b0db4222865111b51276309920f01fa172457e928d093a093c35cc6ab088a520494c934f176e281c705424f8c261e1c1279346893b18643098787241e03f41fc85bd0b922bf4946849d0d721fe4222865120a61de446d8bc7029630d461685dd1ec91ae61b68dc11861127624e841d2521127631d8445044239b497783f9255630ca07ecdad01f90bd69558ad481fb483c9468afd088a184c2de85c90f0e1864373887501fa3c3c12787370ee61de4252876902964a1c0aa836d178e48ac955815107d64ea403082b705ea12745a58a231c1512765e3849d0f362cb45d6898a893b31445a28c3518a6310c30f86b885eb2ac457140fda41e186445280fd178e549451440fda41e1cac30c86130f06229424e88750b7a1e1c57e85611a2e0bd407e8b0b2465345e2b0920f0e56186430988a5093a16f42e4878b1db6345c91b40fda3721da407e523790ea510cac69233807a3ba268bc1d527b2345c00d8029195a510c2a14edb8ac2483c3958619114a127443a806103aa345c01394d90c322c2e0a58306893b184c2de85c90f161e1c946861901ba351c03882d3245605540a49443003a006c24e877514521d1c5e38b0b07ca283e2a1806180c23b6a452c6190c26483c395868b251a2bf422285bd0b921e2c3c3836d01ba351c03882d324560554a21801d003612743ba8a290e8e2c2c1f28b1d08da2c9458d8a0f263e22926d6c6130f0e36b2907c6190c261e1c907872b092e05543bc520f8d621cda891c5672245464e0838e0aa24711947618867113e16426fec5b12afd37ee242847323a937e692892329bc3200c9688805261e03ac6d8816f0ac21fbe2ca85f28dab1b542f247d3803e) (ReplayFast.packedGroup 6 0x69e0d39131000610dc5149137153613962f985951caa57d43dc8855138244d428294b929c617ea21bd13b145244e40d3913109ca10dc84044e5829e050c72a8ff108fe15a45e34437834e44c430191232265069e00180512266069c89c84e52276159c21b44e5834e44e4899913708d62f1c195856b1fe2050ca158baa834f158489991390aea39540d384c90a32497489b83292102000c0ce84e4865313cc23987f111064cbc3de88e508b1069e89984730652000ca9e8409226a135cab48f1310ce069c6b481a3100e42040c59047037e32a489b457580a2000c03845198f5644da21bcbc708e61462219d61f02bd06760ce8dc886530ca4899436b80a201c2194d139226e0ca41b5860d02864202194d3610651026e3d5809b24ba42046d8867f208d0dae1948561227244dc235853f0b16051444f87ab1ca90ca689c913708d610cc0018d8f178e159c2b5913b1fe2047c089811b0286078c68090810c1a17cc62085bf0a5a0ca46b78c470bf64b5462585050a1244fc37986ed18922f4c1b582970da910ce89c8433226612441959133086644c42309139226e14fc0de849110ce227c2c5860d04f910ce21b8461227244dc29f80030866154c214848d1caa44cc2ba8f13253619ea2bacec50f7e1f0440388890aea159c2b5913b1fe2050c840860d1bc61fc482384cd1bfa44d22bac7ab09ae497444f91350b1618343009081227637f4272d047028636c47f84437ab12046c89e8461227244dc29f80032266123c24b84f3086610dc6b4814f028a3c4c8408ff1019218342b595af1916227434b88830a39128e27284a3268115760d38f128a3301c472a44d788e60dc66c48ec485f3381c7f8427d829e4202040c2a7010107d6064851900fd06de268885e8263133428b400391c6000a07dc4d11482274a050c4cd081244d204dc56b0e51022633f85950b62270489a40078c1a5552001c8ef226e030489c80071caa028478980db01b2447c840860d0106026c0019603225e1efc1fa81c32b65020e27991328007000c0508f13011244c40269139000e395406c9081226e183406d911f010623bc0608d8f0136580ca0e87c10e361c8c3928889227e44f428b8cf709924c9c339409b80061584044913101423c4c06c9081000e395404191371b1e00c40198f9b218244cc3948ff10aea15cc3844003a26e44cc27980a11e2644e40038e5501b2420406d911f010623bc04d9603000604c407d912e8263015c0e190b5036d026e89b80a11e2644e406c90810c1a036c88f808301821efc40380fb013644ba07dc0b125c225cc0e8408981423c4c0448082814307d489881310162020c05780a12102278488f80071caa44e447791371d8a4d743dc87c1054e0aa442a888921822c7c6bd80fb227d07d609880b1010602bc050908113c2447c0038e5511de4d7415382a92182014c99b86511bd506e62789134826302c404180af014242044f0911f000e3954017913911de44dc26484cd09a244d489895810d6a04c489f84f705b61c8c76287b910de1c043cc941c826304c489b40a1800e39540179139010623bc89b860d2c061eec3df87c126a2201c4448de3208e028489881f5099213340dc41f591de44dc06080ad010a01fc28b8f9b09e2135a050c0071caa44e401788ef2c061f0444487bb26a244dc3068083015a13444e99001010a1572003d13301ae3c4c03980dd2102037c88f9139010644dc060827d2262001c26484cd226a1024add8dfd0b2a411c0c781bf01423b040b78f9b01d60be2050c4f300ba18343fa87f3025222245a388011d920bf40fa4007a26e13cc06e908101ae3c4c89c808311de1fc44418881265e21c49a880851f3602840038459065715ac17cc1451fe1028606b8f1301ba42040428f9b018202b403f80a10316063c2ca8681208d09f606e908101ae3c4c89b84d10fe2220c997885b2ad655747f881451f35093e82381b9ab7a44d2050c0c1015a021403f8e290ab9022606d911f01ae395489b913309e623bc06080b1015e00d40448d4f00d2197c3dc87c10f7a215444480a10e361c8c89f871301f71ad425486cb2269028689b92f1037a158406c908101b6447c279805d11de03046c794b30a3a44d42ff8371208e01d40df90b5014244bc195913e8113035c06d8e80810744dc89d80830c0244e2041d137227623bc89980891e26020c84080dd01c2395488f802f037244d407d82f9010106e606e8e5501c206e489b84f511de0304127851711020c1c9a888e1054e355a127c5e3226d09360a18ff0810706e4039805d226e13d447780c10106015443f85170263132426684d104fa44d2041c1b9226e13d447781311caa037c88f82d9225e093c4418881265e21c49a88083226a101426695690d92129c2b790470b2a3fc41d88ebe810744dc06080af0d96178c6bf90c1042235ec12682a70762255c04145e38992134413eca07081244c2127c8ef226e030405885170a3a221c26484cd0e3644f433a91348263071489b84f511de0304058824f110622c428b851d09921334268913522624f9c2ca8130837344dc27a88ef018244fc0dc911f01be395413e9135099a19dc28b427da27e06e488f80df1caa0384840805d11de44dc13e85e311f219de12788828bc706e488f80e12102071406f8e55226e13d447780c10162))) (q (ReplayFast.packedGroup 6 0x29c89d81390c5239549f092da802b000c00082bd009a136c204844d1ad24d140b98161014e15e414a81370029058637080010a6652142da820b1ac6067c96d816082e7000c26d9345081235a4add90f3052205ca15ec4db1ad234dc6e8424f9ba23c4c064862d081244cc27980011f36011c22384c92272093c0a49081010a4efc3f8424f8ac244cc00080031fe215e40ad850506ea0b5400781cd176a44ba126c46b227107be23080032c3e073a0e5c0011f36064407487b9025205bc00181cb039244ec897850517690776068850a83473b0c90b8bbe833b159c89c4135889e21ac4c940a3abea35dc8004001800244ca01ac0352c05000609a91312272093400085ff08ca028c29f85c50aae03cc0ce8ff10ad656bc44d92f1260a0c44ab48db1227607bc89a419d8002028c09a8c410a7e44c489c8465049a17fc001814327b2420482381451caa00d406580690f761efc42c88070e76378c26485188147093400080031b1e068c0ce8f132596028c7f880ed0dfe574a051c1a3000609340ce8f1325961b8c00085c7227204d489884650ad6028c5e3913709c6124433a9047029e03bc4d68618814744e42b58127033a3c4c09a9131000215e42f385ed0146411c33a91368347000c126867b1e2606760ce91368207040c6f1419da27204d48988465049a00042ff84f30aea032412785171caa220c0a2932f2ad63fc209ad139049a00042ff8003033a137c2e385bd1e2644cc47781a3226a4dbc2759137227618649aa913f0192159c33f8143208e3f647f8813501d604ac428887f0dde14720d3d13908d644da0d1c24d0006067426f8f13000216f489c85ff09f210140d18e55028a3fc40a7856b210211640e080c5034e219c273818f24ba201c823962b10361a041e681dd225d068e27c824d0006067426f8f131d8a1f0444482fb226d067689b91332272093400184f308d60674441887f0f7a068c89a827d1e263b1472a8145029e3fc4840856b038204aa13ec4db0cf50676899819d227211ac27980010bfe0af472a80cf04fa0bec28b8f13226a132476287bf100e227c2c885670ad644ec7f88dfd0286411c6f19080833b44e423584f3049a000c20491350346220c17d8e552c3e053c21390811ad206743f842fb800217fc067827d033a145a0d1d13908d6093400085ff265e1ef4ab4856b06563fc472a81431d8a42040d18f12857b3da4000427d849a44dc001867b227200042ff80cf090a06e2127c24d000217fc2ba95f51aee23ea0dcc4c909b606e428b424d80024ee41018000839f44dc72a84852271069e0e087d70ad604ac40041319d8a030c689412f97f21a445fb409b90020bec0fb408985aa02fa041d4b902bd001e0eb815e800344dc89c80010c1a42040a18ff1226e44e4000860d2102001c89d80892262069c23091330ad6020c2468e5501361eac2ca925d1b62411c2d891350c820dc4264855c810744e40d391370002183493a9080800344dc09781431fe2020c89c80010ad644ca000c12f000644cc00081c7026106762668f12826306748234001a27244dc0d38461000204ac3dc813123e63952098c14f025f02248989139226e069c2309081025e12340a29133227a3fc42b584f303fa070416a812b10fe3b24443871b186e447a095d2f1260a1164009812a825f44dc84080d3000e44ec0449131034e118472a812f03463c4c76281cf02be1f040f18889075a44d427881308347034c00192cb0cf6132426d913509e2145c44187bd2b8e0af4860412f9caa44dc84080d3000e44ec04491312272069c230818b039e3c4c0d19047037e32a440387bf2b8e04bc86041cf81a600bc76287bb0f7e4d44403807f25d2378c264824e825f022489881a7092e19445db4007a27244dc003818b025e3fc40a28e55039e420409c85672265073e097824c8273366440387ab226504be89b9139034e04e40978e548273001c0c59137034e118489985e304f9001e89b9139034e001c84081431fe21394097c4612266033c0e78001062251c2003d137034e001c89c8ff10ad21804230913301f70c4444d8590800f071489b80d309ea44e430080892262069c2308003028a395402b80fb11f2145c38d84c91ad23c4c039802f1d8a001c3dc805505aa0bf4189911e81f707140698883110a25543de88071d8a571c4078f1305f643049a4911e811344e489b81a708c2022489d860109ea1ad484080fb1fe2051472a95f50df21f040c588890aea23ea07dc1c501a613d430085690cee04e42f0859501f6411c07589f3196a1fac0c588890aea145a07dc0ef01f615d40c1851703ba220c85b912f261e0f6409740fb8316068c07d8f128cef034c45988b5110a202428b86770fad1ad689b8089227613d489c860102863fc42b486b5039e411c33f85950bc2053c4588e550f7a57d235ac089227644e489b81431fe227cc92e87bf2bea13960a78e5481131ad4840814f0d6a42040a18ff1226e3954afa87b9260a215404490471b62158427246b5882a069c35a8ff1028a124235ad13722721ad42ba86c711061fc489946c7a26e44e499786bbaad644ca35ac1c1226e44e40c58ca910064d444e98f13034637848234677831615d233ac8470379178e0698607062220043eb45758006132426885198cf63c4a1a0c341269d10de18c8f992219) (q (ReplayFast.packedGroup 6 0x47cd800f1e2644e404984c909b644dc89880951caa57d43dd88592aba44ca04ac093001e3c4c26d9131226e132489c80011f3644ccaae885710b64bc4441956b0fe206dc7f840938a0a00047cd800b208e03a40078f132272000c07d91310142025404995370316007c72a8bbf0d9a12fc3ec80990b2a33ba050c0011f3603ec89885050016411c0078f132272000c050801f008212fc8798e550b2a11fc765908105220dd2050c0fb226214140008f9b0016411c074800f1e2644e4001809103162efc3ec8129026242040d580a7098616540b78099038e1f6c050413180023e6c89c800b208e03a40df86f7226d03ee0078f1300064d149b795811ad2029e1e094c081433fc4044c1491ca9002e0078f130006002c89d85b103be02240c589ad030a006c014808f052e3572044d1372272003c789800b227614142d893f3226200047cd80891fe2039c5df87d925e21aea044c00b2276003c789956529f6003c789800b227655940cf90810b623afc28293f32262077c00180bf226e44e404484c901420a646ae40a188ee00047cd8547007e0ffc2119133013b216c44187f08113003c789800b227616c475f85052a6e0a5c261400ba26e003c7899139093600047cd86010102029c098819f2102071404e80d303e22014404930f111255bc7f881db001644c426d81ef11f2028400180bf01f61302005c0d30c0207140f88809111220143ee8801093600047cd800308ee2efc47c80090016028404480548263029c0078f13093644dc04091390c02174c0008f9b1a8e136c26e91311efe151c3098a2e814f003c789849b226e020489c860109ea062c6a384c909b644c423b81310a2e220c99780a6826344dc0078f130316126c040934101aa042e15b911e81033954067808081f70a44a9b409d8c0600047cd83ff081244c4899854708ca159c04e400f80023e6c00781312101003e0008f9b001e411c0c88078801f126c07d810b227616c472a9139226611cc28280c3226e01e40c5956524b2003c7f840fba27244cc89b846b01f50586ab7925f1d8503ee899913900023e6c89b80790192062c0c8904702923fc400781612276180407d41618b62141492c400f8ad613cc00185ff01f644ec2d88375135a184455b82d50052003cabf9255039a1f141d2912e81f715ac07d413980023e6c098c19300f1042e72a80c3010344e489a80011f3639540189137090a180427a8069283a1ee497880a1010244c4053cec32265028689a85070e3e44fa040d139226e180472a848509ea00047cd803100d21f04444851709924f9c2ca8e55227244dc24280011f3600c403487b9115a180427a941d2266159c3cb85de80ff1714222407980f2073c03c8e550272042c02980011f3601fc0729137006e04c426691350422347a03cc1390216014c0008f9b00fe039c7f880e9208e076c03c9137006e000c4dc913d00e20524230908122721834050871d0e4a44fc88f837905d244d4040830e814344dc09c80030216014c03f80011f36039c7f88071226613cc89c81492102118401b80a7014207d2085c0790006430408582a705524fbc88f410ba26e03240008f9b006e01f43e3932f02c244f409c810b008e01fc0738ff10026000c038814908c2420489c91330c1a34f4279845b03860714330912f135e44ea0b0c10b0272000c69c410b80f205cc72a81cf11e501fe09c807900023e6c01b8161081207bc03f8e5502623b1447984c90f760a9c96b810d021614fc199817300a6090c2238651092d05ce153800327de0c1a03fd137027244e40b081ef00023e6c01b913300fe13240b9810d0fb21f8409488a1036a44ec2b386010b1506d620480011f3637f4add90f3208e165476093e5210207240da912e82e701fc2649137226604e4023913902c21024001853f088e123489e81730ace15ac89d8ff10a0a078c05f82e3223e1c9405381b7829242020b9d137019201e40b08139081244cc279807f0992011c29f8447091a05cc89e81b70e3a1c9489f911f05d230da0dbd137226613cc09c913903de032428e8883113a16420b9c4c92272000c30686010b06420489d83751bfa0b54823814905f101fe89b913309e604e489c816103de03240008f9b006e000c03f81f50f8e1f2c99787dd1112043428b87f10a7e18042c19081227611741ba8173091a44f4392866105d2447a0b9c24f178d058689c8139226e03240008f9b006e000c89a84cd00fe1f1c3ee810d02c239540b984612c3d05ce0008f9b006e44dc89c9135099a032403f87cb111213c428b8583289244ca0b0c485026104e689b9131027211dc89c4139a26e44c40008f9b2272048e4e987c70fba03242a38bbf002606da03cd137019200047cd8037227201e489884770a8e274c0db87c70026094203cd1390e3644dc06480011f3600dc03c913308d613cc0fa84c9099a44d420480a72102048c9b78dfd0b5a56ec87990470ab2165409c8e55039616aa09cc409008e06d431e84470d5a079a091d137226613cc89c846b0e3644ec300941d0a3a395443f831102923fc2053c4f300023e6c01b846b03ea133489a84c9019218347648885100e07c46f181c5208e37f489d401589b6000c6b480011a6e000c0009137057a44e426d8d69031610249a28123009a158422686e1002a06ac2e1936f2102) (ReplayFast.packedGroup 6 0xfc405280e1071a456c730904d1ff2033c02b828100ea07245559165261e598422b916681d3072403a838d05ba09a47598e271d4e13dc07580c9262d029684482691c7902868a282691d15022e011838724b651aca378211009e03bc01680a1025a429415980ad2bde0c34045818329ee1cac3bc40a1804602848be959722520b741aa838728d60e641999243029e532c84881c301490286131838728d6008ca3783990666565c8a283ef05b202840119597228a0e1c8088ff9039a02961ee884f10820e42050c38703b628a4680402381d20e1c1f2802328d6565c66f925b025a490c0a2814f07fa044419089a9009e240486180a5177a02843cd80f90f2e262450f8c21131a092c37986fb0dfa42248948ff9277603440e082970f664c4c96591e917bd03e659f86ed167503a61c383e5004651acacb8cdf24b604b4921814f07fa044419089a9009e430c052838724860f9466f890101d22ef414b9313259603e41c680fb8f3e2e0a07ccb411442308c43d91e481d32404ae280a101460e3461493d7184d028e5c18b7d0dd22e02011c38719be001c0518023014b1de451486b100e2006c021966d02b5008e051800719be008c052814501d102961c3815b008602740384023800e0e1cabb8cdf1202565c074804300e2430c5de80a501421bb437580f900460e3c1c58b3a80470e1cabb80a50dda001c1f28cdf01f62b4c92686a9052e0ff469280230b6e49da07dc3872aee0294376800707ca337c1c6830315724934354829707fa349453390da814b4e7c05240f995aa0e3c1c58b3c81d30e1c051815b05da1c42052cad7071a2aea050c0a105ce30da051c00712020292050d16704c6465a04ec6af0ef1008e04e838f0045027652a838b14c5001e1768006813328a494b4007870e0fac3888006812b29bc58d8b2508da1154049c58526650226741826522ed0206aa78e8280f357b4867405589e605c201fc5732b5500d61138a58806343542b58fe08047510c1c68a52801738ac82082652085002644a8c8f1975000e73093771d6100064778009210244dc0118001019e0222000c00b226a000c899956927da1f040049081004600047cd94ed0111000e0118009210200d4018800303aa081a018d133227200d400490810046002c89a84f90bfe44dc235808900124204005913500023e6c01880cf014601a489887c11112145c26484cd1ce63c4a01ac03f1caa062c2b08009210244cc89c84730ace44ec02a8203226601e47899137009a00d48984055a26644e42b3913b007e39542b080092102080c899913908e60024840802303aa015401180f900023e6c018818b0012420400591352266101402e807700f23c4c0cf9047226e03a4067803500d244c43dc840b0f46082401640558316002484085f300f233740cf8f12807f00248408149004744cc7f880231fe2002c89a9133007e069cab4403f80023e6c433925d2c0e36c4a838351208e35c48974035801242040ec800b226a13e4afa80cf0f721f046a78855111212a44e094b30dd2165492b913e804715ac89c4009800600240e291370272034c3038f13012644c401a84c91ad2062c0f88023100900d609c8f13006a00fc02b8080807f002489b860701a6002c89a84fb038a01dc01f80550a3620042c0403f812a008e89b9133049a002c89a8405265e44dc01f8022812b04e478980932262013400491370c0e034c0e2800b226a000c402888303e207dc925818b05fa042c0474093806a04e47898009226e181c00591350146020201ad13308c204e47898009226e181c06981c5001644d40018405012644c489c85670046219c9978807110600d46544093801644d42028009226e181c06984fb0996145c441803f265e008a01fc19d0013002c89a800909e244da004c009227e44ec0f48001000627640f1815a8013002409c8f12801323bc0049131012644bc17091392266017489b81c3001644d403b800301a6183481b8ca5111200d60c581b91ad10026049912f05c2070c89c800b226a01dc0008f9b0a8e00d472a809500b200247f8809d1e26026401f84cb226d00fe0059135080600047cd803f0846215c42e88550fbe129c0868595031606349ec9046813b133c81c4095801644d403b9139012644bc0e182e1006a39540008f9b012a026478980c5099e57ec9ee409988c2183a04ad139012644bc04a80d3226d0256005913500ee070c17080351caa100c0008f9b0a8e00fc99a84fd10b6200421184c9099e3c4c0208d470316077498c911e806b015c23f80cb259a00d2049d1392276002c89a80011f36000c89b813901a6183478989af227e024c72a803101461214b01941d22621f04391804d1112447c0dc9318812744e489b800b226a00047cd9133012644c4265809d0131024e89c9137000644ec4d7913f0c5a44cc0059135080a025489e848d01250266265955c812b1c7404a9264812704e40494095a65e220c76440938c1e3c4a040c60f1ca9005677285f2801f1654263400b801e3c4c0408041012644ec89c80011f36000c89985670016024426484db226e44c40de95f92ab9002e049913b227244cc2b39355010200047cd800b208e03a40078f130316068c898801509b644dc0f78601178e22bc2468595227a13ac33086871a9a3232040c0932276126c04091368127)))) (q (q (ReplayFast.packedGroup 6 0xfb62148fd70852155425f813726c10916149802c8417084401641e19a121dbc00b852b0efe1dec3c087410e921d343be8783048a2c4446080a924424b1c94e820b0cf60784a05420b8ef61df446080a90efe082c0f083ec897f36bc21c802c895b4c1c55144a9a2da466c1fa9094894f097c87b44878526045a22ed57d0a6a15f222dc55f008e2e7a22bc60320fd113e9818c06888f1a44a44405b80b656c2067c0cf161910de29b9016884f193c6ea823c874f194c11e4035874e00d457743a784520e9a211c3190ec220d468683610a3e049e093857c880b57f416941fb8fd207ec342440384960b561c582d487ff0a5c59443eb914a0d5474a42e185c2568a1eed1f728c6483219cc38b06710f6664c8b7d190231442908585071652d21ebca4d020e32021eac585083a4cca1e6ce271d5e15bc74e43ad87962ca21d5c79b17f10ea621f935f00bd023e102923880bf172c257805f087a1b7c08f8c41011d0e9e1128a92874b1e241de912c869b17142e3834c816f02dc704827104ca3e1a1c8c00b1c5e096c71643838c621a221bcc3bd0c090dc6056961e86830d0413182691c3d0d0670e827b1fdd0cae984960b21490c46a398e7c861f0ef411a834685fb092c14c42fb86060bfc54f42f9849605da06ac98f0ef1031e6af80d5018e3802170c027085a121a16ac31907050af60329266853b187c87a82290d224de20bbc69105fe089c0bb429986460002148c107050308a419e862f0b4620c213bd44307162cc213ac2292a8509ae2e58af884a317247b940e981d23cc2127c389086d07760e181dc849b0e2c695424381fa582210fd4432aed078ea21939e81e303c41a0403f83c600fa105c77d1ce9081e24691a683ef078c0a041f58ef61df43e9952a83e31e6c59641ef8f2e2f4a0f3c1d5166d076e3cd8cc083ab1e6c5b841cf96da33041e78c0e83970acc39b41c98d4a1c120dfc6911de637c490e41bda886339c59b838f156906e61c38ef4836f089430e8c4c836b1a4c8ba41ab872e533a010c22906060a2c0108812835308a417f8853243d069e20d86990452522c87a41a384523112074c0e91fbd06862e28af8830b171c67e4019803216f40c2861a833f0d0c9a7419d964254148fc413daa26195a00cc019030a186200cc6ab003204f436c819d10ea1c644ee419da5c226aa00cc019027a067c0c29239033a4294a278c828033067436c813d244e067c00c85eb014350b439940198ed628ec3138f970d3e17b40ce86d913561cdc06d80df0142125c0d093732a6a00620d0c0530c4e111c6d58d9d257a4eb4319419f8bd617b409e86d913aa067ca72869f0e6d067e2f585ed13aa1b646f680be833b54a40c2c6d90d5627745d780fc82e71aac6df41718efe508a09ec6d902e24ac409e81711d724a1a09ec13d0b8e0ad43e24171aa5204f6355813d089d05be0b48750827b1aac2cd86290db20b8c82986830e0e1caca3d865526120acc0b780bf20be038414e8321076e16f42e2813d0bfa49ac30b94271bb905be341872b28f60acc979410b9b2e39da07cca8d0de62a2a074c0e901f21b6c0b7877d0b82508c11e81a902161b6c328869f1542012c5e6416f8b821df4a56410b84223cb207cc0f90352042a09cc25f1131042e2e080f915ba3e5c074810b01f21b6c2e0877d22563e5ca1184ad0e620e7a09ac5b70f3604c64478aa5044a2c22094c3a90f19043e4f28a5b03da16da086c3870eed042e36d84e92a06179207cc0f9074e042c25a85c10db60434af0810f01d212b43be812905c6320c4f092f3267e1d9ca9485fa82531df425a84ad2bc23004339942c821f03a408584b50db63cb42568f03043e03a493c94ba821b1df4a11839e82171b6c0d085c101d21b6c4ad85e50db617043be878d075635ac2968745074e036cac886b10e1903e636d85c11c3103a62e0877d07722bb2069d4430f322d02067c24b157502963cd8b12811f13b40478ee32655028634f8a3b1f2e189c3a0810f1eba04d204ad3d325e62bca011c0232b2e451405080cf04ba1c2c877408b9452050202bc08b0046565c1c3805701a6028407480a5028640445a081211ffe2d041c38779145221d435886ab08da150c3ad8ba5012903a6acb802301a60284045811903d248941c3854f01d2398413a90cb2692057c78d8d43031e4132074c25d04d24c2472740d38116008cacb80f901d2010c07c80df023201c42308057070e008cacb8145202225245a0808b162a053c1ea83d70216034c84490b904ba34ecb30907d216242ac85990bb269210045f38500821703e4acb808b04d609dc98490ca81a7565c02b80f90232042c06280d322b63d4c12e9349221d042e04583870046565c0a29011162a2d041eb83870046565c8088b4106660e4442088050f3207da07cc057070e008cacb8145202225245a0894501162c540a78333019e0f541eb80f92252456c06a883f09e6455a07cc949128a0ccc13190912322034c41f84f32311033e8a2826322f9015e0119597070e015c921814f2999015e04580232b2e015c0a78043019e03a68a2825d261243ba067c0df00e2565c1c383f121864224537826b2172598485886672175015e04580232b2e02841f88111014a050c08c83f1014a55d41f880a501c2015c12e826b04d2393c71b8eb1269259840748e0280af) (q (ReplayFast.packedGroup 6 0x115481f8a7882470e341c58acd02ee0e1c3cb94b7181102761c38775071a0e2c5669443070e1d1c3b3876517e651f40cb81ed18060c3c04e8bc908aa048c3558ce282472f245f98c09061a048c4bd41ed871a0e2c5668177070e1e5c0f68c09296e2f220f6c765032e1a4430f87670e8e08841c381ed071a0e2c5f98acd08aa1d8c81f88cb14f222fc1de8643069210740908be483db02d4a2181d98f362cd20cbd443180a0e345b34161816a1e641f9412b8c1e1012091c301060629e205acc0b016a048c6218a2b196207640918c4302c21e14655817715ee302c095819716d20c64358955f196d07660b081a78b8a0094a41877882c3302c0918c4318ee058465581d91389065e605812318864fdc9534177981605dc3b4812318860e4c91a910a82ef2da40bb812318860e5c8618cb10496565c0004177871a302a091c17710ea048a0bbc17728862da20bbc1a7195632c40bb8af70346232c0cb41779962092c0d38cab03da302c54c838d02ed07b6658824b06a20e5c1de8c0b071a0a620f1c24b0d2a068c1148872832f1d8c0cb8c88834f32c40d38cb70db21aaca5784a52bda2da48f58c88834f1e7c60541979816065c63b87671b862bdc0d3826b18b9076600c92a682c34a9c358816103430e5c3bc4197a54e058443a924119622da4125838d02ee2a640c1c3bd072e0a620b0caf702c2310c20e818316d24d4c4138cb10fce32220c1d0f5105e230c43a8165196105866cd86b119121484a57928516d21d940558cb08257510c1c48b6882474a9c60540b58f42329a04dc09b04ca09fc8b2409ba4f64652035d1b70246470c27980dd2136037c8ba80c1015e183c03591c90c1a11ac05a8145202a15ac0fe81c10256026a05ad09b0c1a45d479b8fb302c232844e587c90f96201c44480b506063b220b0d1751e6e0a9c15490e9042208eca3592fe824701c4b0f8043235a3ecc09191cd236e4724200854708ca058438190150292426a091d1b70c1e587c038801b0086048c7d991ad1e6e062c65081910292076482c91c9202a060c4d68595237a133c8db84650ad61902091d1c32c3e46b403880431f66183c79b846302464722086c2ed176a345203bc2bf266d01d665c824b16d501ce34893fe802f01d408689372886252400b892300e62ea4112872080eb0434a218949002e248c03a8073072e264403b87fb0fee1bd49ac938d12c20abc92d407780ee043403a8073240225f4570810d288625241cb87750eca261412587471322005c271807313f60d2c95083e509ee51f43c58f15133a186a086c017098601cc17f810d032e0ab2086c07703da13740868221044a07a41138199098e24ea0ccc39725be23d2086c2ff288601dc03a8073055620743fe8d75032e07a40868d850332254491c894c832f01dc40e87fd00ea01cc0cb410d821a1e6c4a1410d80ee0bfc03982ab103a1ff46ba94430f3e0e5c0d0810d10324d6490d879b13c625a437283b705fa2612086c073021906860398387071a04364a8895900321de4372810d12a506661c4831900e60bfc112836680ef138c03b890e821b2614345861f0be901de3cd891c802f0434271807500ee01cc00b89c7123a06844d88d7311561ffc6c28199128604041de839711c64a820d0d201002e2744271891d021a271c03a807700e6171457c89bf0a5256841dd4017a402005c3cd897c802f005c00c879b1336263200bc10d07be078c900801709821e6c03a807700e6260427381a0898301d403b80730b42229c43c84c1298217143cd89811b6e25c2260c07500ee1684455884d077a0ee43cd8937133e258200bc6d709c6130403a80770f3625b491183b9002e14044ba884b115216820f1c07500ee078c46e88a909aa35cc2d0879b034325c40d0897489ab04341efc79b12ed078e03b83df03c61af4360901f10ea26121efc01907be261c3cf89de87bf01dc36083151309043608684e5021a0f7c4a18e311336278a1efc10d09ca0f7c086896907720ccc27184c109aa52921efc10d09c6247427d810d00ea01cc4e885bd09fa212c3fe83df032d13f6086899100ea15eca21895c89f704343d08990821b480408686d709c6130403a80730f36243c4be85bd1b0e54fc4b08937133e212c3fe8d8512e22b846dd410d821a078e3cd8986821b13ec4cd810d03c6141c90084fc8a0f01d44b38db3131913f603a84fd1b6625f4718893689fb24cc71890ec83c7043427d899f0f362582086c4fb1336043403b8849109623543fe8d790d82261427e850703c621d44b344fd89fa26044eb8d751c62272227ec6e109f9141e4a0893b00324c520f1c76503c64a244eb41e380ea1b84acc8221224a0e1c37281e2821b138c03a80771216245c48d85070dba212446a8d790d8224544c286ab2b321d94aee810d04424494484450789c601d44858db3121d140627184c112c225b44be899f0dfe24da27dc79b09f513f611a959889f70ee427184c113362634a3b85bd09f5138e99c84e289f748044be44f7879e0f4c4b044eba0da413c333906689c7480427144e79ae6107c6de44e5a4022742271c97d09bb1e6c4e844db9e3a3d643338f4a89971ac430d8baf0485131e00c879f1281130e3cd892e89831b0c36244bf8f2e30821f6cbd91b5d07860f08daf0922054c51441e18ece14ac1f681e1267d) (ReplayFast.packedGroup 6 0x117c92d94cf069e05d4818408b870e03b4003944301e2391404540f581ea0ef4875822d1aa903d61de8233263903c60e8838701e2238c4cc40f18f5e1aa40e88387013246ec09080f104ba51ac07a814901ed09763d786a903a20e1c04c91bb077a0484003814501ee09ac7a740f79ca6008c1c6800728860e1c07b835906a62c6c5928a6f0c3e07dc3cb892d117a1ec42908a2917fd07de5e08c2881ef394c3d7868b000e008c1c680f71842092c08ace5704f6448207bc023071a2324011838d0f2e2e64611831d11da486207ac1d100460e1ca3582231a862edc07b862481e3001c011838d2c2502660e88121000e0e1c18680f5013205140a181191b4e03c41a2823f022a035430d834d092104560038f4e81330e1c04c87430ee902660768115070e510c04c411581ea0e1c0e88223047e510ca3580ed029201143058d2f19ea34c4aa5878b1a864d043b3861b03ee045207ac007061a07441c3805701ea088e471834a81eb0e1c0768007061a1ebc3578651145203d208ac023071a03dc3128ca3142d03dea2183551a42153a07ac0071b4a510c1c38141015a0ff43324057800e1ebc3578da503a2510c1c3814500ae369c3288e5881db008c06980ed070e03dc07a834b022903d607680f7070e03d457d81d18046034c08ac007071a088a07ac7af000e008c302865101ea1abc17e8da481eb0e1c0768d6d0c0a1944014811528d6001c0a4934103a203b407a944300de3694770854f1639074635783fc813b24040e84007870e1de41c394b70556001c13493ab288602743a3876705da015c15787410242008c12e83b707ca565c137425d813a13bc24e4007a7560aaca21809d0e8e1d9c1c394b705da015c15781210dca008c1c6825d06460d1c00383fd028a337c2ce8ffb0372159c5f1858917e9001e15593ab0e8e0e1c12e94430dca0c8c04e8767296e0bb402b82af00460ceca2180068693337c480810c86770e1c13742fd919a0d54581425da7560aaca21809d0e8e1d9c1c394b705da015c08e82af13321b940118789076e0d141f2825d04de095c05c8ebd264109be1f5925084bb0e1c3728023288601c40a280df1f9606e4408846b04ba09bc89342eda8860e1c1a592a105da2d941de83fd0c0a402a157c387296e58941578387296e1b94011838d179e187c9d58767178e0aac0908bc50a421a2c3a389990e82027413482ed020210445e186db0dfe488c76885c7107a0e94258926c85db510c1c3834b252e0de495042af870e52dc04e887d004602741c683870dca305c12593ab0ece2fdc155812117d2510c22a85852b2e455a156c76311164c42155c7af0d62008c069809d071a510c1c38ad1158a2b643728a290eba2b4c565824b0c3e11543b1903f1196234452a88bf111a1edc36e8369158e4c4456485cb1b0e0f9455f831d07a621a41b1856523ad02761c386ab0ef1008ea218387004652dc04e8b3f04ef1e6c5c140238046510c0f8c1f1168907b6a5b8f4e813b510c3cf87971681024e195925a8047510c01180930bfe07b404e812d8f362aba011c093070e28a4a21877502421d940968b6116ae16141558a6f004504b61c381ed1452510c096845504ed0aae1c3846104d228a4a2183b704d6337c4808bb5203504b61c381ed1452510c096827684d70e1c3ba87470692047447a87791452510c1da926102be19fc7e6864f00ed04b61c38461012609a4a219597025909a63ba874704d6186c3c5826884d70fe40a7834a84d328a447a898b06fe0ff2096c12d04d237e2096c093070e1dd43a181210ef228a4a218e9d1cb61614131825d1cd6392413589fb025a047408890a5138608445c792e684d70f9458d8e8683db024c2309443070e07b4514877502422d8c3a3876516b616144cc8b7d2b2e015c502845506964a845b2878b24c2186c7e4915720ca0b3c1fc82690322380a0f6d44301a62af2049d44301a6024c55e809303da1184a21838717062d043728b7d0d2a09ac36c86ab13d6562434e95ed0e862d8c535944d08aa0aaa135d44301262dc40908b5b0b120e1c0f68b830dca2df45bb8a29083a28445b1409383da1184a21838704d604843cc8b6f18e62cdc3728b6d0d2a1d641568b6b145210745ae892901250ab61c386e528861b6435589eb2b121a74af6874312522994a2682aba2b20bfc134918d2c423a8213bc79b166509ae0698f11037904866e181210e8a1d1c2ac878b254107b6a21879d18f9034e04e838b071e034a04ec38b071e0ccca218387037a2d043ba8a290ef21d143ab8765166609ac04e85bd0c3607b41c7944307162cec59684550d162ce415583d504ed0aae1c7944307162cec59c861f045216f45968dbb1bca3b346e28101082a059445e88c7116e20cc3368ce5067609a4a6a8b152bde3922135d4430d623ffa04ec38f28860e2c1c38b410ef202740f6c6ab1ffd02761c7944307160e1c19981bd14522ccc3ba876516762cb422a8b41013a177429487570e861d1c3a28779167207b413b85c51bca450430d8415020219fc0ff81650e7e22f418d928b116e2c5490a8ce51bba126c37394d50f121b3a0f6c5851249065e2948dee813b510c04e8b35071e2acc091c79b02ed02761c6838b159a05dc87d838d02462f2404e838b159a0e1c37293ab032e1d1c3a18767068e26dc5f983bd1806))) (q (ReplayFast.packedGroup 6 0xd5e1a68bfd04062b2c9208b33190e0454125818284070d345fe834f10ea080a0b0c8bf044e3bcc0b0811486ab1724265416182c222fc9b68bfb03922ec20b0c35515961a2c0b043558eca0d5434c869703de4a145fe435580464abc114939b171622fc9b6885317f60a5c53b4203825e04545fb822900460d5400c8359004604046dd8067020e284c1019443284a2ccc236882b17150d5608a8bf706ae019c1ad8101287e147c1aa435b97ee04bc114802306b315c408a4357822a148c1aac0ab28862cca1a9ca2b02290d3e0b98bb0869b1e5c5ff416982d2368a1a2d30d1a8a3d3a1a0c1e10a56336202fc43f00bd022e57a808a855b170400c405b80b603da0b0c76513d5008634b80208247105420d8a3703dd02d628981ee803302d40b08123159a510c59a9109003221d4601829d18090766125824e82ef10740f740b58f3602d2091c12302ee1ac40d04177824205dc17681ef06820e5c0bb81d90f3628a45f982ad130630120ecd24103b205da1a0c345068205da1a2c173024705dc09190fa86831e6c601433b804e007414a931307850c8eaa48d5b01090bf623b81ee80d3118403442ef8c3e18ba176c79b00cd087610e86f30dd2334215eccc71de2332210ed34b199907c680d946e83df07bc43a8da483df07c40f782ee83e307bc62887650ee61a9417641ef83de05cc6d241ef90fa07c401192410cbe07bc5ea8b4505f2092c0c18a8683df21f40f886910046490432f81ef0f2e1e6c5e98b2d0496087490c88bd118e22dc40b85da843b008c9208227030629c20f8c87d1efa07c43cd829d129507c67be887d053a510c5a241ef97662f4c36e821d03de0af449341ef83de49040f8421d843a3144177c79b179d0af60118bb317a605cc43e86d105f22f440f78bb317a6490410e817310fa2f5459681bf179d08765d98bd3190e07be7be82bd17aa1e1c3c48781043a21f49c181ee857b1e1c3c48781043a21f49c18c54843b0bbc5ea821d28860e245a2421d85de2f5462a82bd05de2a1ca218b45180e20bc4618319066608745ea87890f0e1e0457686d1186a314c81e8621160a30ec20a8af9178e30bc1be42ef85de1e6c5e186db03dd0bbe19982bd14ae008c3cb8bd30da21e6c5e882ef160a0c644a542ef8da22f443108787082a24fc57c8bc710ea3104a9884a117910af63c487810f0e51dc15e82ed98aa2f5216dc07b0d710af63c487810f0e51dc0f742af861a4342155c79f00cd092676e92d883c7039c12441738d5605cc36c8dcb0ee61de43a18397027a4f7a0e5c3fb09520fbc1f8908c82e71aac0b986e10396195a0d1c2ef245223da08ac3ab193101e61eb83d880cf3684639802305561b7400c8be910ea2fac34894431662092c0c18ac90452019c5e286b106ee0acc03c406780322fa443a82ab0046510c5f58b310496060c56482290ec21a44153861f0e3625bc0f181a317e2019c409883711960a1413d8f9305b60f6c37d8114855700645f48a7505562b2443a8beb1de6231c4198ba928862cc2155c01914ea2fa443a8beb17e2008c34882271de622f44638835102e0aac5e292411662092c61f903f291e0a145c4847305ee3b44acb84451a910aae011801914ea2fa443a8beb0d624fdc59882bd092d09ee011929481373bac55740038136000a0bac1c305b20774403817484df008c125875f0632202c4178829119e20d4338426b90d6588432e405b8bba2a5200bc01700b509a600b8ce084c7005cb13425d802e1eb2124c01712c508ce00b945a845b005c28d4201802e4c5a0e8c0171e9906e600b84bc82eb005c5a3411f802e092208ac0170f6504368d4865121c903de351830106062a12078cf5504a503b605892f91d6d022e98a88a321d9015e78493630ab1008ea219597000f008ca218901000e0e1c66f810c800f0e1c0e8802328860f94a358007029e3d3c1db8321070e51aca2181a50c35008e00380d31c960e1c045946b000e008c1c687750e8e2bec02b835503ee1e5c07b4057800e0e1c04587750e8e2bec1868057004605743d781b9145203b49b8812120220e340788fa7171a2f8a078c057000e098c54a856b1fe5022e0768007029e248404540ed800e03b402b87af00460e34069838701e204840ad815f15ae2b6408f8071131e1a8456993fd04961bb44bf914a81e3001c076838701aa001c0698e4b0f5e1a8400380ed1b4a015c011838d070e03c40458269022a304c5f78589202104561c380070f5e1a8407880ed0116183c24a8023071a1e5c611824b01ed03c6186959301ea03c495989f481db1ebc357800700460e340cd805700461ebc1c381b920221aa40ad81010d16001c1c680d301da2b5c61081210c3e2fbc08a8a2917f904562b185830822304ca948bde81db015c01187af070e06e480886a902b60404345838d0f2e087c61181210496187c5f880f701ea03b45ff85630b06104460a952917c103de02b800700460e341868a8506023fbc1ab912081db1d9c1f44099815a26a449890610401022e02b802306820d6c1ab811480af03b4003944300ae39147f1814080af08b40a2838703a20264003817501ea1dec0458da50f5e015c18386b30eca03da116c1d101320e1c4718afa82eb0e1c04c81d1000e022c07880d481ef07440908023028a046447f82fc81e30ef409082350dc2) (q (ReplayFast.packedGroup 6 0x1a4453741bd95ea0184747412b8f0e0a54781408b8aae37942ad93f9025612040f681210eea1da43b28747026e12c43f78221037e0ff40a780ad19be044cadb94010a8606f40454543994611b495d84fd004646ca240c12b0ab6155c3c18de502a612041f08771042a13ae0b98f4e8903155c3c1855b0f0a12643b882148257156c0958779162e0dde0a983e0825704841bb85570f161e1c00d84eb0e8612040df923f025513ae2ad877509b7054c0df43779bca0b8e3588f4e8037346400d855b0086161200dcecd0b8a24340298ecd009a058409b804707c2006c2e285cd0962110c2aa85870eea0e5c3c3878b05c61e0c84986b30e56510c2a181591d6a0ddc1a089ff262a162c3cc87ef0a3201842ee81cf09d6136c0c88f648b17162c6608b711926167c65f458b8fde162c1ec84fd1eca41ac0c88f568b1717541ec4589a3f248242398ea88a87052c93085428b0f04dc3b48771252d161602881be8b03285c51e803b147d15ee23e89fe8ac308a450c41e583ca13c2054c0a90a0a50522aecc9f0c6d14f629789951b024c2a281c4b10a0514e61f08651037d146e0ba851a803312c40ba80188a6702e4956452b8a421d6c3d844c3896a13a2260cbcb08ed0e86083853282df0e840b782ac874318a47a8954102de20a425a9359052a0e840b184c309c6130401640ef82ea12c428a85570852006607780188a071db427144e584ae0c1a0e9c1d302bd0f9e1f38538886738f471d846b1c710fb608a85dd1df90f9e1f38e7908de46921f3c46308f639ea00cc4e321e600621ebc4a90fc50dee87384851c850d060e995b68653384c7e984751f8d07d6799905503223ec20f0c0b11d6a10ca077c0ef0eda49cc6ef413b87ce07d2071c30d01c504dea21852b0ac21d9c29e81210aba4dcc6d484a5145236bc68d945f0f0612c41eb81e11b361aa421c848d06824e4cab885030afa4dbc09b813b029656dc1bd830d1a160fb41a68eff219241bc8638e3f218a432c266832887db436c85f96372b350f5e2ae8da909624dcc3b3943102760f5c272850287af14f42ae8a290ece50c409d8da9096214ac68d945f1b5e568cadb814d07ae4dcc05883ed0a87150c4ff4575a1b2121472045739d46165c75443dda3b60f7453745719e9211bc701456f8ade37fc2428f468adf11ac2398e008a6f14dc83184851c6514de2358536870702f49f183828abb1d9c29588ba8a7b14ac3b3853d1da5150e1688df5090a358229ec1730a7717147a74539a35239f423491b08a6f11cc71a4535aa2e13c2261c4c30976138a299c5210a99007e2f2801f081258d2296c36702ee25aa28ec79b149904a63bf84b10252138a28dc4b106fd14663cd812e8a2f1a445af451582ea12c42ac451382da11cc774439f896a0e7a230c4610a2d1446230858e891711842c9445988c211620f7c48b03dd114e22981ee88a311440f74417882e07ba231c46303dd143628681ee88d711ac0f7446988d207ba237c46f03dd11ce23981ee88f711ec0f7447588ea07ba23fc47f03dd120e24181ee88e311c40f7450b8d2a07ba283c69903dd140628a81ee88cb11940f74485890a07ba244c48903dd115622a81ee89fb161c0f744fb8b1207ba27cc69b03dd13de2ca85d089e316542fe44e78b2a14f2272c5950bf113162ca84c4831316540c441878b2a061a00cc5b50031138e2dc8018896b12d400c417d82fa006225dc4bb003113762d4801889ab17a400c44cf8b4a0062263c5e7003105e60bc8018898714e400c44c18a76006225ec5c3003112c62df8018895316f400c44578efa00621c2c0230709111e011844683d307a422b41b7804606da217c0c5085d106e296841a893b008ca7943e982e60fa224ac02323c109ee3b0827a8043008c0104491804630fa02ac46300a911e6011858c88ef008c69f44678046523a142c02305090a260118288850f008c143428b80460a2a141c02305050d6e205835a818f0bdc063445f80463132134c05904d104e60118138887f008c524441d8046402220dc52b0c551066a4093288353008ca3440d381a606a2085c0230215015606480548823008caaf41958046535a003c0070329101617c8aa90352308a200c1ef08da4aec58d891116490fee3cd85b687e72e4c4698b8687e32b4c60b8b9323c2307a1f7c41b03dd0fae247846703dd0fa69428cda87c3236c0f743df87be3a8c27c8e9a87bf13cc2788e9887b31e8409743d7829650c21c5c49907150f5698a8da321d90eee28881ee8763351c20243ab8d1e07ba1d2c3b11b990af607485e4843b087415e41758a5a0062068c0d102e90bee17d8a7a87270e4c553830314fd0e4e17f830118410e3e534830314c50e363cd8b76871711e40f7438987c209021bfc5b300310df6991801886f31e6c665437783ae27344e7436d852e2c9219fc05319b6568c19f824086d310640f7419d9a5a13e40ce43678b0a07ba1b1c02b23150d6e2a9926c86b307bc2e292391b8a0db217cca5f157a2b6417c8b0e86af127ca1f434f94ba041c54840cf81361e7c067434d869a0bfc1808a1e869b27b44f342038f6a38420dfc36d092207ba0b0c787257101fea94807f0c3504be0119325069a2ff41a78bf704062b2c9208c8717fe2ccc08a812f04960d5c53b822702c206fc40988cb17f60a1467c86d11459) (ReplayFast.packedGroup 6 0x8c00f8f4f296e015406a80290085035600d83e48117326c6698ccf12be335a02ad24101aa316408e808b01aa05cc02a802314de04641869593046a04e40c1411981aa04740a1808b0232565c0118001060e0994328916b08f645ba08cc0230231050e0b9802323761abc861830d02330464740411d80aa048458d80d502e6008c00f8af5005246ec50486af18b20c3423681190b06000481091c88233091c14c947d04aa1e2469a408b81aa022c4fa91bb061e110408c408b81aa05cc02a8023061a29840458e64823303540b980550046007c57a81191cf9035602a801f01aa29bc3728f4e82330eec2808b1881ab28a406a8055164a007c090846d0ebe2bd427e865f2576187c2838b1b02ee14842a48891118621b4467864303de097c80140d5803e0b8c06a41118f2e0eb459f40f596820c0c5c140d580aa56242368023003e2bd406a81211636160c8e440d580aa04ac8618a6e81431e4c8b940999c4239ec04080778ad6045202ac01b296e3d3c00fc01f248202643bc86af0eea1d1c02a946b076e013c03b81a502e1015604c9241003e28aca3e94b700aa29bc0118001049645343cf85f681330154920801b004628a423681210eea2c6c3b283672581024e04980991d0e11fc8eb409988ca11a4745405580aa00a4920801b07ca008c0214093a3a63a1424291d080ab490400f87750eca51f43a389990ef217fca5b80930132123405084a90c36053c9508789059e13b401180012336466402a919c81431de404c848d01261abca5b9241003e1dd43b2947d0e8e26643a085ff004600048cf919b2332467489191a100aa1bfca9485c7094608fc4ce85050b76003a02ac0231a8e3cac268805504962d4c3cb8b508133024c3bc86af2482007c3ba876528fa008c000832b0215024e3bc86af2482007c3ba874107ca27ec1db804f012601dc3c64093a4820f944fd83b70eea1d1c0d240439cee467c239919a803f007c47a83bd092650ac92d83e5296e024c18687750e8e0d2c021814f0331024e186925b164a2984011822721a2022e18082ff0f49007e920925b005228a4a678223033204843ba811d040a23d43ab87650f121e2c1de808b0ba606fc20a8093013205cc225801f08890266920925b07ca00a41868042812711b458d92bb06ce225a045c73d11e9010e0118e7721c209c48b44029872e183c01483bf035604644c583fd013206c2014c02907fa01c40218222805328a406e80b1015a00a42ce84f10952186a014c0dd015a0484307801b0c3200a40a28ddf0116490400d83e519462c6c2a7802309f63d9c84c8607237d022e920801b07ca2bd40308a3100463b7a014c0dd0c3202b4307924100360f940ad8d43028200a419280f5069618140b98c591416150c3128a4280370684920801b072e050a00dc3b706421dfc090839725424a9408e8111068e006c11a8231132e19443278093011635ec3c68775082612ec25984f681270edc19092a10efe49040d2878c80370edc19092a12482006c0d281210efe0edc1cb80d509de111419092a10046186c0a783e680370e5c3ba83b706424a841cb8347254a0844905960b023a01dc0498765131e006c0f080a08287247ca358145028649840f8408b815e3af41fe815e80371ccc3b2942d2452104a004c01b0ee61d143bc85cd0f0e048429d808b05b6055439b870b001101be3c3806e811714ec00d878701160b6c037c06f1e1e484216dc08b0036125a095c6911649022e00d853b07c21e1cb1183ea80b70c3486f805b223500d611e830d25ba3ba49198a95006a435c78084d71c81006e00d86b10a75006e2e581370f161e1ca218121025614ec0b982db0eea1d1400d808b08921554ad19299040e4a5a16dc1370962171429d85cb288621d40b982db025604842e687830ee20cbc00d808b1d2211242aa833f09c200241d98e7302964c544ff87990b150cbe2a881bf0aa204dc25885c50fde05541ec85d509fa31e48fe846324110b6e2e28121262a510c25881370a76075643a8173039e076c95181d50a520a745ae41d5815607520e7c12f181a2cdc2cf8c0e82570484a2184b10b9a17142e5813702561fbc0e782db181a05cc0de42db826e04bc25885cb0baa13f416d887502e6305c22a91fc85b704cc90441cf8f42073a169d105222a11ac88841cf826e12c42e287ef0242510c3c3853b10ea05cc7e58075047a296c48390cc837b29ec98a8c13142e2f5c16d8b3682670eec2808bde82571a2c2e2812b1e9e04842e69443096217142e5813710ea27fc10f82f902660a7430f8a6b168237cc5a94133843e223c3f7863b047a0fb4202910508e64452095c1212886171429d887501ff4c543cc879b181e0a7459b40098a7605cc43a85cb0f061e1c045801b2886002426f960f2a061cdc14b87710d623a42004d4430036022c29d88750f0e172c3c5934d0b8a05cc2aa878300121dc4358820708923a4427083b30af500263c5878705a6022c004962107c100263c39443011614ec25885c5082a10a4004934312021cbc24b814d0dce05cc07f92a30d7e304207fd443026e1fbc07f806119463a3a07fc17310ea4a8c07f8691039d03fe34887a11bb500263b987470f161e1c1699443003604dc25885c50fde05cc43a808b0aaa2754095802d026603fc19783a5279206f40048ca306da))))) (q (q (q (ReplayFast.packedGroup 6 0xc74260861f0a8220da0f0c12d03620f3c35b810d95a6026c08681e114aa1e5c56b817315a208f42db8467207e11cc88741e1813604340c1818510ca2b1c1b4914f088a0a5c0b9870f20ae4582086c10d1b360412086ca2b01364ce44f8812f021a565c8ad8ff7031b15ac8aa410d8096052c0a3804324c2421c7cf818d209501b63cb81228097008c08687790d5e1aa402590e500da091c8e2820b04520784665420b848e471400f810d0ef201b43548b0f03c34d340008667236101b608687790d52082c02590e5054208a416d806d03c2471216dc10d0ef21abc105804b21ca007c18685b7266245ba036c01f041604343bc86a900964394150822920ae0a54036810d0ef21aa4a1582548543091c08687790d5e082c7c291c5021a1de435786a90dda348a123c10d0ef21aa4105804b21ca0786ac981e122dd082ea5b810c809728a402541f580d24bac288404b809607d4a15926083eb0434b0b91c30d5e007c1d78ea480971de4025810d218652dc9a6806d8002439412d8311064e45ba025c10d0d5e007c94c9481041604348df905500da014c025804f1cfa46a479981f51f62030c366410d930646fc8d884731cfa183c8df8471238611cc73e8465235234ec8b78caf021a05cc514877505c234e49b88769015e02b4058909700fe337c12b85fb028246748e0900f137a0b6427f856903a104368e191a91a7645bc359810d03c3096c9a6800083571404a62405780120a4c02b41a78d664a6c45c852f0a62110c47e92e515d255120b6c0ef02da005457e81e102ff1acc0bf8e0d0b8a04dc1ac861b159e14e421e8e73029605442788559017a4c0476782571dd202dc919856f0a6e064451a417f826e3f942788539017a4c04272417d89f2142c66a416d9e16069c09140ef83563d3a00ac13708ae12c40ba824702da05f428a85571d9a044c07782a1077251dc0bf82db0eca23a4204851b070606ac00a42db848e05b40be84b10a2a03bc15083b908ae51dc35982cf86ee1de20bfd4af02fe1aca150d44305410abe27c850b0a0e334443a8cca8543091c0b681a102fa14540ba81130a0612c42ab80ef151212d43718ecd1a3e115c15082b517710a96237910285431054080933f0eca565c15081532c3e1de4a72898e85430f843b283e500461a2c3b8800102162c9453782ef00c50256149809481df12c404a8295096202541a2829301dd05f62588057003312c40ba855708622fb428a8293052a00620b6c4b102ea115c09b802302fa05cc3c280f7061a14542ab8ecd022610c4016816d1b8a587c0a981e10b3a422c091416d8f0a04dc01182a1028e05cc0b68e711cd6387c2b5939682db05b42398475232a19443b892b71dd105b68c48489231a19443b892b702d90a863c28e6522e208d6239916c82fb091c0be81a1096205d42ab834527261454098823d03d208d40a88947053308f4098853f01ee0c341188f011c82030c01780690f7e227cb1b848a846b054c0f4c023296e03dc157417d896205d42ab8515026e008c0d08131047a05f46e2961f02a6186c83990e7024616740f4417d834208f40988247096205d42ab82e10a2a04dc0118235149e336c544840d0a36140c2718a1d02fa340c140887504aa0a6430d815106f6439214cc1230a661674185923307b109d688b8e5108e6441a11ac1a10962115c13a84b5046909d60d0823d026212c428d82750db6179409b808f0b3908d62578281046a2bb2140c23d026209d607b830d0aea08c2123c175253508fe0b193d102f108c611e813101ee0c3486d42238da2132a0f5c6290da60c540b986831cc608e2091cf4f02e632fc2838f4f02e632fc0d09315024607ac20a83ef18c6172ca2188750aae2dc4660851f015507ae09181371926068498a8f4f02e632fca21887516e2330413a864508aa092c46590028247068498a933d1e9e05cc65f8c7302ee048c1148291148a1e4463192fd118e20cc405944316e1048e7a78173197e31cc0bb81a1262a43b40b98cbf182a00ec24a8cc10392330a090c4851cf5025629e8cfe80c7392c04a931502e62c242e2887502422b9c0918b0f02e62c2456c9443157a087c17c80630fc622f40f58ac2824321d458785c5026e2bc41a286db2a5211546e294431f962af41258222812b04dc0908095262a392c28c85cb2a52371443a86db28863f2c3cd8230846b03a41e1423195a6115404d8223a2aa455c2428e5a83e3174c57e41ef8936485425a4095a62a025472541e18b8a371430d4095824202541ac41b18f36514204ac173036204dc09094430b8a336cad182550c362b3c6e282051a0a07bc28a817515120e2428187e3012a07820f7c1210b8a186c56781732b46336c09b8afd28860d0427880bd1202142428281ef054a12ac3689045054107be3f192870e661e24368928083c31e6c919812e83634c540d5c7650eea002430d815106ad04860908e4b001252dc94287450ab2520c09093148307510c1768b5b03422bac1558c8502e621d40c18c7e834b12a46c341a1872e007a0ccc46b25b9060e14e8c8082e3008c0bb828082bf0e747ba414f8c9228520a1c7590eb6045209cc75309c5047618d83191655046674f8e990b2e38ca07cc5dd0bae28c206ac0f9151d02e62b98e3480ab05e4aac401fa482007a021c25704aa02e40138140803f) (q (ReplayFast.packedGroup 6 0x46c02582e106b610540d0931502a20e54876850315ea4bd42c082df21423cfc0c7905c81e30df428d8163073e2bd41ea4075819610540d080cf262a00cc02580c302a60f843458395070e073c3f781db05de01d4483915c81cb4c54198840909c2075409440cd81ca0332067c0f1019e3c92072c6b3088a49b43c88330819f033c01984fd026e0f62067c04b0066030c0a983e10ee20e540d088251d4e033c8f380e50aa60434887827104be4644172915a821b194420c40f18066012c061815307c20e540d0853f09f63a9c0df80e585c6443c138825f2322456c51c826b29210336203814f24d9013e02580c30066054c412839507c21dc406680e5019e013a072c15304aa086410d9033037d013e025815307c203340d084270ee205441ca8825009e014432688fd1d22111439686dd03e60bd496e812d021e11cc72640cf8096030c0a98415037d033636d86df0d65032e02584db0185028e58d81771649013e74984a7229d00ce01980c301ca013c06780cd1c4a028c0658e3a819b051c02540cb9cbe04dc29f8ea71d36125c2b586a90a22045444d824b260a58aa051c1510095013e0d080c30096054c06680e5018600cc0518e5f019639bc12d8e4d009e4a64a4082450479028e24b80330d624c04354857f1d5a0c3472282f701ca397c06680c30196012c1ca814725923894744829706ba028c10e810d16f608a40788b7e819b039406180330096033c72f8395028e05447128e3b07ca3a241ae80cd092e0f9474486b10d524c042bf8a6f1d5a199c74d40cd87ca3a240668e6f0d620fd47ff80f4831b092c079c0fb1681033e06780c281cb030c0258153018600cc072804b14560e54a4840e58196012caea8e4d1cde09cc5d38eaa819f054c02540cb8d5e032a066ceab1cbe099c73740cb98ca012a019c20b019a030c02580cf072a068435486af0d62012c3b8816b028e05445d3912722b63fdc843830d019603cc20c8215027a00cc03487b90f764c149a8819f01ca0634473419f819605ac032819f2ba606b40d782cd0f19067e1538f1900fa062cac581be81e7449c18682a7019605ac02580f3041e0b2416382c50f1a3c64004802f033e01a40c592e2841f449c18680cb1c8a05ac09e803300d21eec9a882a7056e0ae415a8f190f1a01f40c5818f209656dc26e413da192524486c40cf827a068435486b1041e033a109c30d047a436209ec25f009603341c380f1027a084c31c86a90d62169c6104213819a012c12f80f1070e1ac4354833d105e230c109827f8f363352109c13d04be169a09ec6a90d5e1ac40258cc904960e545ba40f1870e03c4a3088ea81e31aa41c380f10f2e1e7c4da8c2281e31a2c39386a90d5e1e7c60b86ed1839033613280c3009603c43c2813d01e20334061820b041e084c10ac04b028e1aa43b8853f02d655c4864915b22aa3fdc019856b03e9084e032841a841f0e5402540f181e209fc1389113174e4322105c065092d03c607880c2827b08446b240f180960d0c0b5827f027a03c48af877128ce1abc10a821304162b92078c20f2baa192c21580f10eca530c62d40f1841e013ca3e80f10ed2530a09ec065037d030e0bd813d0d5e0c3c188831b1c26030c151824081870acc7d580c302f604f4354924106c609541328f9e86370c3c0bd813d0d5e011418881a104810c46108830e85670c3c15980c2861f3e3c1878fab02f604f435893011c8a1aa49a68f9f04be208c709430f9f1e05ec09e86a904b64d347cf40c382f604f435786b101860c347d584b9061e08f47c793070f3e16da187c333021a03da182c697199504f609e817b00963f3c1828ceb1ec10c162b58fc6827b04f47e983051f5605ec6cd817300960e5451581152922145c1258f9e827b3f4c0bd83051f5604f4187869103c10c3e2528c950d260782182c26704fe09cc7cf8e13063e3e3a0f0c4a506a5030e0bd81370f0a002428a85590e8a4a140618fd3004a1fbc7e881e105ce1a5c174c37319390b9e64b85d7191507862ee85d5197e1a5c66240c3801215647e7804b1f8e0e54061856b0ace3d8401f8fd08187349c0bd8345001215643a2855f0872030c00293191f5612347099285026e2a5413887d11f1d030e0f08f8102f600242af848d1c26030c0178fc71f9e14fc025814b00d23d843df856b113e14420f0c17b0012157c2468e13018600bc7e385591f9e14fc02580690f7e227c24585110c0615ac7e88f61072a00fa0bdc04b02f63f4c7e781e11f8e11cc70993710c1e34e40a68f81000a02b40588f610ad60b9c09b80090a2a156491c88210a62268cadb8fd11ee2180c08142e7809605ec7e98fcf1f8e11cc70981e1072a34ec7d5802905b63e7c171825b1f1d0b8e3288ce885b734e40578047060a095c135c6a126d107867e78fc308ca3f1a09ec173027905ee7e384711f9d04f60bd8627061a1b84aed813d03c105ee0bd849704d505ee1358fd3009630dc1e480df061a4c0417482e71f3e543c7ea8fb90cc6123c62d839502f629ba135c32904d61b8418642a1862a12e2123c4f9048d071e6a0848681d7071c6d880eb1965091e56b850702e62b42105c651209248b411e41e1856600340b99336825b421c71d8265211d04360d0931500960e5435b81e1030604b43ae879b1c960434569817307ca2afc56891db0922) (ReplayFast.packedGroup 6 0x337c0e34059810a009c05680c3001e036c015801d193e070c043805900ba18340cf846b05fa036406b81172026367435084c905b62b740818f5f1fea064cacd41038382040c19181891ae23dba08bd0231f7e03460e0842e810b01640428cdf01c9021602c805d004e02b4061800f01b600ac00e8c9f0386036404380d701be00a405880af2026367432886a109920b6c14d87130526045c0928085023e3d240689102810b3eb48be8f29200e064c0428d71173a414208fc11f1e1a096c78d411f81a244648658f910cce1c8cad240d185520bec12d89ef0a020d3c7d0405d81b2021c00780df018600ac02e90b12122118c85590130ca20b6c83e825b2111017601582fd08d6429c84690130ca241e416d825b21090166061800f01b2021c06f802900b2017417e846b214e0b6c0d7405d81b2021c00780d701be030c060802b216242447ee8efb00ba118c27982d9039a42ac08f90131b3a19443e184c91afe41f202cc00f01be035c01380ad0186036c015801d193e070c1e281c7010e00a409280d9025a016423180c1029e0b6c0784059a0523d247e4918900b2064c1fa80d1143e143c50b412d85fa11ac306812c8387186c3c595d11bb904b60e183c50052009c00e819f262a31cc0e38125025a076c0ea82db1f7d071e015801d038d076e63981c3025a07547d48f9d07ea0d7459b41d5838610bc08395071e464f040ee412da0463b547af8d9d09922692078c0f11ec63b64814812d200d03c602c81d522523e8478d80f122ad07560e182dd06ba07547a48fc9101a143413141d586ba0b740e1846309e6053c119826305c64ecc12d8fac837306bc85890911f063f7484484f305b20734073835d040106be17e846b214e423484282e304b641e20d6c00f01ae030c060820902f606ac8598fdb210e3be4857819f16aa039c16e80370372114413441ab801e035c06f818f1e323d4c7938ed706ba0fd403384fb166d063e0bd801d0186064c0c7819f23ee20e4229805d01a1067e1b38c72831f00dc0c981c3001e037c104818f099236740cc950701ce09a49878417100a07748c14199a05a409c2329024831f070c19189a5205a401427d83f500cd06260c4818f0332427c23590a283330c8c4d2860d2039063e7dd846b1f6d062679d846b1e81060615684c281d3100407240db815a02bc1f180d9010e003c06b80df018600ac01380db02a603a4350901300ff039458d80a3029e13ec1b38af508da4ce474b807f0a9d053e8f38fc523c646148558f45025b0174078c4f303260342072c0e523ae476c23191d281cb03948ea846523a103a6007801d01b6053406c8771004e021c06186b31ac6038ca948dd31b3a084432d40e585fa11ac8e740e3815e095c0588717015a0f8c26c85fb013a328c58d92bb09f60f748fe86072161036e007801d010e035c0768029018602c4056802714521dd40a0876502b6049499c85fb012d036604380c307d63674a948f4e812f02bc95f836f0a860272043c0090186186c7a7407f85a23bdc2358d6080bf04b40a780e31ce1003e072829b010e04dc00780e5003602c401580f1018602b4013801d01b2017c0b9807f03e603a49fa85fb0a3656dc9498cac80bf039404380090186017c30d848680bf007406d80e50526021c00780c300be025a06dc0f101b50366a218cde810f021c0b980d881b71acc1f0408787c203c435981bf07c219446ce800f01ca006c07880c3015e00740438249072a095c028400f81ca06fc007936902e60a4c186400f816200ac0df80db07c2039400d877f018602b409b80090c3606040b981f30e5a1cac2fd878d19b613a419d800f073d060600480f1037e0f8407288fd1b0e0c320b4c48508d639ea072d44301c9038e2349188810f05cc046808701c5039607281731e9e030c91c80c32a5236740df40e5834202b401380e50302062425e90ad01b1039606180e500ff01fc0df40e5815a039405885fb004e0504061932102b20e1c080804f037e033c09493690c0e046c1be812321da2bd498a816901f103c60788ba1072a1a8443a898e81e303c45d086a1018602b40df936906b604dc0048d0302b1058e96e8ee908e61194723414f88ca11fc735412d9cd246042399184825310cc242846f2161043e0878571031e41942378e36821f15bc0c7853681e31d94058802b19be505499f40e5826e03669b481be819b06ac09140c381ba0f8406e80c3040a06fc2759368818703740df80c30ca204241028173026e03740df80b12972033c066851506fa146c699829b18bd033e2c480cf1d3e11ac75740cf890a11bc8fe40cd819604bc3cf82e88187030c06e81bf01b2038405880af0056007435984490db62b0447b8732819717542ee8122818703740df80d901da1d943509369093e4cfa028c05103323ba203ad10f08e64402028c2f525ba11cc0fc404f8096030c0198153034205440279529267248e43fc81be809f030c02581a10066054c412838707c21a2c3b880cf262a032c20a805100ea013c326887506b60b8463d8317066e20bc4619561197901d648680751e9d02761f28af500c20cb200cc02d193e00641e140758186032c02881a1019e012c019815307c21dc40a38395104a0e1c0b98fcb06b60b842be80cd0012046c072844900ea03c42ce809d021e361c2ae82bc821f))) (q (ReplayFast.packedGroup 6 0x308c057805d02e63354181917101da45b202ec0af0ef21a2c00f8059161e308c10f8ccb0eea1da45be95e319a6033c17f8aa9052e0f94537805d0095033e05787790eea0164665868b003e2c3c3b48b7d21ea20bc40a8229043e45c411a828a815f016461194b700d71e7c66a40598ef2016435780d3003e087c9a68001049601ac032810280d70164357806b01a6007c10f934d0002092c183808104421c3c00f821f28562e0c55e8b77052e04743464059a69a0164057801f043e03c406740d3803e087c9a680010496016405794b701a6033e06781690095016602c801f043e000412580df01a6045c3bb8769170603d40da4117803e087c000824b01be034c03280f10d5e040ea158b83157a2ddc0108b4081e3007c10f80010496034c514942b16c603d422a916c81a7019400f821f02e652dc5148775055e000c3b48b63157a2ddc5a084550452034c53586dd0e6603f4871892b07f2072a06fce81060e490c00f821f009605a415180d58d5e3a92040c00101120204333940480d7007c11e813103d10166a1582568007001c06c860f01be000c025848308d601ac078961f26e202c42ce800500b245b479791b50c1a040c05a84cd01aa32448d7800908b6032c62f84bb1b01040e630830317ad03c600380e90095000e003800301db11ac025400381b2000c00391a505fa012a001c007003e587c02580dd0b3a00142358059085a18340cf800319d24c5463790e281bf036430780070e3621d43bc8775009632bc3b4846b01d234e49b880af0b3a337c8da80590396037c12b805d09ea18040e284c900020b744bc822c81bf03643bc8007009603a469c859d008e1dd43a28173088a336cad180df0012347c1bf40e988d60bf48d240df8fde001c06c804b08d61dd43b4877910ea05cc00f8d3926e2111466f8863236a072c0318601039d03560cf8c7109f63242003c983003e3d3c0b994b70ef21dd43b480db01aa19e402591b3012e118c8d58d39008e0014120800681b752dc02580972c4246ac23191b281ab3d3ca5b80d501b3025c02540d5a3961de4a5b8173003e183c02587330dba1b6c2138f3521ce296c1dd86d101a9033e92183fd000d03263cb8c228187048c27d8c84818311548d940b992020792054c5331bad025e04b81212365025e235846f1cfd0216004813718e901fe01380cf019611b202ed19b08d6467a001c003008e183cb0f80ed0ef21924011805d0ece10dc2bb840b00590176307961f2c421de4324817318b223f432880b1000602bc129800f0096000403f805d0812315c14f407f91fa587c30780ed01ba02b4103859907820ee4a218543012e2bd4acd814524c21892007c6190c261e1c0078155002303743bc877526e20ff46c5400f862a003ca15800304aa14e403f400f87c2003c30984a90b8e1e0c30c8771037e49ac324875509c25494273400f862a18643a387750432055429c800f03ae0d949648050801f184c30c85c70e8e1dd40aa81bf062a14e410c84a902e6003c212930100a1003e11c819d0c2617243a386190eea052c18a82190952171c0df80cf0a72009c9358e730682003c05c80111a3a480a008c53708e6165c8f8400f801e11ac2428118801f15c4064800f08de455c12f9102801f3a747308eb31c4e0f3433380108007510c002801d001e4da403883e10ca2003c9b48003052605cc1869597000a007403880508007001400e800f26d201c46ce802b07ca009c58d800306ce030c236874b0e8202a42bb4003801e4da4002801d00e2367436f8173010a543c6c9830d0005021600795970109009e0608027090a11ac74340c386ce13ec2368af503424ce4947936a810b4da4328808481833a248ea847323b50216002801d00e205cc042408783621cd2042c13f00a101fe0258195090a11ac0118e7a804f3a2c23791d6801f001400e8071037d00160158027003a02bc05680b10182030c007802901be035c002817310ea06cca218cdf04ae02140a9814d010e404c03f80e5193e070c0d681b9025a03c2043c00f000a21d405880df015e06cc042877102a6035c004855f010e0fa2042c00510ea003c06f817301ae1dd43a280850012155c66d808795821b6c0d18732810b003c00288750186009c0569443145205040ad8cdf005605cc809810301d10016a21800480bb01748b6846b22e1017607b8a95033e46cc8e384630bb246ac17d90130ca23cd202cd09908d64252002c0d9010e003c06f80c30056001402c90b3215e423c23290a92026194416d907b04b6421a02cc00f010e036c081800502f6016400e80af015a030c08b80270056327c0e1818f032601748ed8839205a08446b8910f20d22e74489405d80b2003c04380db020600140bd8193006e007406c80ad0186045c013802b193e070c06f819f00ba06640e080e72a9210bc3f284fb19e101760c9802b2026367416d86a109922b7419182931fee0d348024059801e001406b80c31df2036c1cc8087020605ec01380ad0056007464f81c31ea6067c08b8ed72a921f9496887cf1dce03647a384651e860b6c0d58d711e7d001605680c3001e035c06d80870206045c013802b003a327c0e1802900b20214002805d08d6067c76a931518e60704b009548822f009c0a08767029a1dd2081c027015a030c007802b003a327c0e18029024a) (q (ReplayFast.packedGroup 6 0xe541f2802f004e10542a782911649006e4868001072a2e84354801b0142055435086a50d16061414080350f2e060c7c281770c8e231c41980af13ee287c6fb8a02815f008c1488e4a81532e8435293391e9d0286000800902a2027624f85588017002c138839081332a7470d8bbb129d025e0b98e4a8123019c17f95d6811f0aac642406d8012157a031c79b0ac100d60d083fa805f000430d8155037d0066000830d0012018c01780190abe054c024805e80330004017806d00c600241ca80350c9a0bcc00c92692472054428a8797012100660008035088610c403686490c9a06845ca8109005e1dc4004808f08ae14543c6811302360064819408f800200d4036864d072a0bcc017808f026e1fbc04b81a707ca02740a6807e812f000404781a100c601b45ca803502120e543cf81bc812305fc57e4035834204d403681a1172a018c01a80498f2e03da01ac02f03420c3486d90d508d6084a017c06d005e00c60008009091a4bea017c0010a7e023c031803523ba0c340d08785047a296c86d848b113e1efc86a8e41068a00241ca821326361eac0348567005e00c4780929b009100d600083450f0a01b43548009026e0e540d08e0d24e22b3c30d86131a0a054428a943f09e216b405e8257006901b60008063001206840368785012200946be815102a61e5c14c4091800201b4047806323ba06843c28a5b0a7e0c3411e90db091622744028345092e084ca9b815502a6053478090711f123f840c98b4880db0004004806d29060092036c08f00da018a047c79d00c501c600080090ab214c42af8515026e0e5493083411d9e0dc40ac406380c638347a740639e1600040d0806327b60e540488b3f175220bc461807114561e146108ef3183501c6048808f00e2141c70a8c1a811f00040d0806327b60e540488b3f175220bc37a8a1f044a528c5ef40718002008c0d0806327b60e540488b3f175220a49458c13185204dc0978225061a10b40f8808f003a01c404b823d1f0a113c20a959702c5025e1d481ef03d50246000839504ee4f6c17f81a100c608945d4879b105e294437a80b318da0d1401f8e15055d00fe0118ba9105e205417f82250f360c640d081b72426335418a823119a211fc2274031a1ba436c01f803081131e6c8bd408195b24fdc08240778d5e383a02cc0f91469012e25e8f16803f0c041c7400f825e076408a400796ea1e7c59c4003960e12b2000c98300ee012c5148023012e000400180d3000d000602580770046007c00780970106020402c800102e60fea041c3fd257a35b402280050059000603b800f061a008c514800122e22a5406083928003012c03b8023010211ac17e91a50ef201dc0258023012e50ac9b8841d24720b6c0004081a1ce11ac8714077801e016400f94b7061a50ac3bc86af047a008c03b8f85260e43441c9879b167e0a7456b40778f2e0162007d42b0046003a02ec3b90a6a0f5a00bc0272c3e0392008c0090ab1003e02e8a29001e52dc008801700ee02ec9808141003e0c1c74086af290101de0448083002e004400794b71306017461e80771dba2484000810b010229ba03bd4b71452050494b8e45060e01dc4b24089810628a400b92610772238c1da408380220d2200bc011001e52dc4c1805d002e24045de89bb000228a49218081013204541328b42802f28a44c18017001e52dc04180a90e1e016414b87990139020e00b800f296e260c387959300220574080940f003e1dd414b8745001e1de4357868b00220174000898300b20c1c085948103620db4537934f22f20bba03bc01f1d020c1c3579298802f004402e8001130628a402c8017012201dca7a8089013101de04180bb0162024402e8983001e01dc0088a290a0a125c0df86af01421fbc057805502f212f409c40af945224d2050c3b90fda06143ba8747076a02bc3c68009014102be02e82bf060d020e02e8983001e01dc1dc80111452020c3bc81850eea1abc3a383b5051e074c05f81bf015e13c42679282815f184c57e80a18f4e5742041c09100ba260c0008017002228a400380990106022602c808904ca0282048c00f002252dc722930115e652dc7228a2901c24c82008c00f296e0c9c0084077a96e000402c80d9002f28a480691a3233601dc8cf4011801e1de424680110eea1d0400b86e324460b049234017802217fc00787790096123435780d5054e010465781610c362b3c30980dd13b2024400b8149015d005e025800f00ba000402c80d706ea2c8475d8461002e21fa06bc05d0002260c02c801f051e29bc0d88b2504522262048c90113b5005e00b83d107b62cba020c0d700824ce404840d58ef2007c02280d5001d0366537824b022102be8cf919b1e5646643e6900c802307b4007c9831452036430780af01b6000c3bc86b30dc2004430d8009095205841fe80ad016213c400740db90d658843ba87790e860bac35940af809602bc06d80d3ac4203a2057c01f02e6033c51480af0005033e1fe8045000a0902057c6dd0e6603f4284860f02c24d5c30d405da856565a02cc05d296e0164861801f043e50aca488001031a01e60358c2280bb28a400f821f00ba36e402c80070ef250ac3ba876501b6524418695930d6609441c08b0f02da01e202ec04b00b2007c10f82fd08d6025cb1091a480b3260c00f821f00b2) (ReplayFast.packedGroup 6 0x2dfcacb81a1001a144c4dd830d052e0eb401340458026510c32f8045015e197c009944300761acc0b581a1269a01340048dd900a60aec11e405382d600246ec81a100ca144c02982b514cd013601d81a100ca013467481be809b197ca218013015e00ec359934d0342019428981bf00a61114533804d00be0c2459283e5002d0136009944300760684026805f80ca06fc674829714ce014e03a8485054901363738635015e510c01d81a10cbe1acc368806507ca06fc0138415089633a40d88b1b009a08a40b2818100ea23142918485270d01163cd94d48077037401d9443015e004c37986ed0cbe1b9c022802900a61acc53386dd0e6634ec02f82970141017e1f280e5164a08a40d840538052035405d860f017e0884058817316fe2aec04f8225008e588469c8a69052e0584002861b173e038a022c03b2886004c37986ed008a05cc59f8b7f2b2e068455d822514d20a5c1f28b290796031a022c03b2886004c379804516e608a40d08ad4808b00eca2180130cbe011459c81a114ce0a5414b825507ca2c8c06340458076510c0098229008a068453340458cbe0a5414b825507ca068404380c68077004c37680af016e00eca2180c48077068432f86ed0de6004c0579443008a02c40068173047a017ca6a8b7315aa014c0df841505c60fa401d800919fa2c9a029cb730cbe51f4120805312320fbc0bb8b4f085a2d6202fc173290208f432f947d01621dec14a829701b603841f28093123201b4051400d808a2cfc3598b7f0ca20034108806900be08dc067c2ff14d1011601483fd019e01140028173167e01a45bf40dda886004c37680af018b1ac406240b7a88602bc05880130df61bb437e80b7250a03163cd8b3e816f02dc05f80bb01aa183c073845501ba41f47f68f0d018a0742073cf8d20f23fa478380e7018a070410040dd8cbe199c22a846b027a013c83d81e31fd502de32f8865016d034e9988ad6818f3a1c3338e56816f38fc3338e48815f1e6c01640a1a63e2dca03ec23d14ce09d2034c221157608ec06e83fe806f510c59f402da886004c376865f0dce53548f78b3e802706843cd80130de61bb43738ad515ae1b4494f879b00261bb456b86f315aa05cc56883510eb2197c04d802d14aa0a5414b825507ca06c455f847710764514467900308d6450a016c17306a2197c1538467207e089c11e845508d211cc0978137219643e49b4825480271e6c00980ab005a004c18c851f006e019c00485590aae040420a807d118e20cc05740378a3e00b405880130c3e1484291812f00d2199c2bb810b098e22f401b807d8d16512a034c521025e147c058868b0c3e0c643ac824b0cda23443db8127006900de01b8f4e807b103c07c402d849600b201bc1371b3605dc033402d8f36004c18c802d006e019c2968068806f004c01683ab0c3e0c643ac8137025e115433688cb11a223c43db80350aca47fa016c02d0026187c18c86f30dda1d64373803d00fa0f4c01b8d9b0cfa0284afb88bd018e019c9428745016d031e32f88d307e62f7414b8a72816f00248fd8556814304bc294852100ce145406080a123fe159481540a18ada158c817407d8eb2027441b883b11e2233c33684a5025e15b429485210ac6019c81780c10a2901a6252812e807b1a440094037984a2a0c14b81f6805b004c18c875901da08ac4178829118620d490c86630f1e0272009c6f30dda1b9c009879b005a306c60c91ef0da20a9c18c83330d1616dc050824b105e205425b849c805b004c15383510cbe05cc4328ba9105e2054016868b0d5e0c341258225050e019429c8512805b1e6c37686f302e630943698013175220a49ac839b172e0a6c31482a70666210ca3d40138de61bb43cd801302e63094541829703ee2e5c676903504f5004e1a88c1914fa0a5c5c88b2508ee20dc422839a8017006c29f8137085210e41a28009005e15643a2874b0a624a14a2180bb01a600640168211051a0a4c10b8921256a00dc009800b1dd248cc236812c806f48cc08a400b801200bc2ac8745250a00643a583450016004e73982c316f1002e004802f0ab21d149428019087214c4214802d024a0a4c490821704220d1428a8295098a0a9c06980bb0a7e031c0098d5300d21eec9a892d70016454491981f48017031c03e818b030e02dc6c1800a8027031c1ef8203045e004c0c58191030e002a009c03700fa04e43e3801301ce4cbc7138e23007a116209cc03719e601f2096ce671abe354c0fa41258872002401785590a6210a43a29285003200b400d82950e1d008e011816e8243008c1f8411f8046113a08cc02305f1045e01182ee8223008c902410b8046108a084c0230d4d041601182908207008ca3040fd804617ba000d269000103e6011880a81eb008c1fb40f18046214a076c023180d03a601187d481c3096400040df8046097206ec0231dd9036e6b2800081b3008c9cd40d7a702000206ac14d0001034e0a580008183051c00040bf82a6000205dc155000102c63b88000815f008c19b40a980460cf2050c02306690276011835e806b008c1b0401b8002054400d80090139006e000801b17421aa40aa86a1088a06fa017c1510001006e0d080010152006c5d086a9121a00bc1ca820507ca021c00b402f8002008c5d086a1014202a400d890d0306171c35481550d16)))) (q (q (ReplayFast.packedGroup 6 0x15c7a787730e8e1d94a218017030a5004432828f26720074015826128760c4a015c0bb1a8e30dc0b08614803b00240ef801d09aa56dc3d383ea803b1294777401780b2015c7a787730eca510c1868061003a02ec05f953725da005a00ec00904c2095400e802b089a0e2a00bc05700b21dcc3b29443017e005cac68052802f002418687730eca005c02d818280c30684028944300d2125c03e8275079e16da02dc1071f463e5412d8fae802f0144a2181a100c6005c1a690ce80b3015c7a787730eca510c02d806113760164034c0bb2a5101863b9874100a243c4034905b00da002c0318f21020e02fc7de405b80ae3d3c02d806121e201b4790914904b60c9c8bf406da886565a030c1a10ee61d94a2183e513760ee402c80bb0c361e1c2e483b080b71dcc3b284a500a2510c1868059017602fca9b806900c200046a884a9017235c402d815f00c501a618690f122fe08a425c4061a8860e8c1f2405f8f2e000a02bcf4f0ee61d0c3b294432bb6372c18687870002015c02cd2f704f1015e3b9876528f61c3c3a195db00a701449ed878f044a4472028c1a11c963d3c0298051034212943b9876500be0c3407b823d0262437c02b805900c20934182405f8012023c3b98765094a014c028806100da014402984a50ee61d94030805f281e0c6411486972bc6022a030cc9d19aa334429080aa80bf00243b98765094a014c02883190306017c07a8107105e230c0308069193a335439f8cd080d31d9418c806900db1e7c60e40698f3e104461140618e72148464b893d1939017e5238a5108222932029c00900a2014c3708f4f094a1dcc18a8dcb0e821d0c11082512b3a060c20a80f9105e20c440a889300be0184034824b050a0c0c09783a1144101a608a83a11499017e418889300be1e7c030cc9d0742294202fcc290d26308a02cc009190a1a4c64040539e9e016407b805106320c5402b822508be20bc40a805f00a60194141405380b20c5402b822500a60e2a02bcaad0d262aa2029d44303420c3402983a72b2e0982029c05101f220a441a81a10ee61d5c18c83150e8201640be805300be027402b8c690d2631b202bc05101f220bc37a80f728864f6c02b80b3005e546c528405f849601e202cc31500a2015402bc79f27b609346114055985233546c68aac80a701dc3d484350e9e1d0c481838a80a3510c079404d8f362942022c055143d010e125844680631294018812e805f00bc3d24031894a2bfa017c861294100662838170802f27940ab40119466292c22a826c8017060c004c00b001202fc00840098012125c00483e080175264004c0090062005a004c0090162002c0179285012a0062017c009008a510c0d080b100161dfc09b804d10ea1f8c11e802f0086014c0ba855700ae1674299830b2ae2014202bc00b0a360e7c5444053834208f443a87ef026a0b4c06583ed025e0b9c3cd812f28862d8c6da8a9680870134005802f03e6068400480450fc608f443a9443026e14542af80710fde04d416980cb00a605646818043015a2d3423e805880a721d4a218ebd04ae4a1c028402f809a383400580090fc6510c09b9239005e08140ff8515287e01c43a98ddd0f124d6c7b584f115f9013602280ef0d650116005817300ae0062013c79d166d00960998bd7016a304a00bc009017e116c2af80052c3d0056044819a8017510c0128015002e17fc1f28137017600bc00485150abe002c02283d8804b00943cc8016804b005c2ff802509d62c92012c1a1010e047431d80150342021c09b846d003629bc3af802f025614541148196802b005c2ff8137004a1fbc3cc8014804b00940048a2b0f0a005c1f2802702ea14542ab8101082a328c5928a6f0342021c0958116804f00945158785002e0f9409b8ca308da2c94537852903421d7c043812b045237bc3cc811c804b002401287730e8a0b3c2ac4025802e17fc01283e5026e009c3f78ca2804f0f9428a80bf004d009601280b1026e068400b846d09fa013422b81750a2a0cc408080bf021a046c0898d810a06153c00292b704fa014c2d7804f021e04a2029c0170596176400a404d802e04dc2368025001217fc3f785d5009a014cb0f800508b5014e00b81370bfe1fbc1f2807e809b005c09b846d09fa37a405881a1018202fc2a98eaf021a0b2c88a82e504e20262012c009002e17fc1f281370aae157c0ba80bf0fde328c23684fd0baa3abc8f6847b2411005e00b8af52472005c57a85c5009a014c00d801715ea04dc04285c508da184c5678025005e145427880bd247602ec35982570a7248ca012c3e1017e0092029c137002e2bd400d8a6f02e62c941d5861f0342021c95d846d0ebe00bc1ac82290a2a105401e95430c8614a446588bd2aa219a40068b2a802f0f9402f8053247204dc00b8e8e80bf04dc00b812f00be48e499d405f80120136005802f0abd01163f780cb1d1a477c23991d8802f0f94022804d040a02ec00b800b037d013602283e5010a013400580538176009a026c009026e155c0ba87ef00c101161f292391e9e0114004804d250a1d142ac80c100c101367a7887502e64a8c0d080ff024501167a783e5026e1fbc2ce8175096214542ab803b06d6009a01dc6b118d5004e11f9558801b1bb400980af2886031401d8065288602bc00986f30dda197c0228173167e) (q (ReplayFast.packedGroup 6 0x2ea43cd882f148e1bd43d080b3197e352c63340338012004c6cd86b10006510c0028225003e05cc0c18c1d16722864097800d020e1484088826f01fa30343118415183212640378222802700240019443003e05cc0c180050a16004c3ac800d00660bfc59c8a1904962ea4af48107105e20c439c88cf112603f42a584650cdd00ce285944302e6007c00280331672092c5d493b1093900ce002801f2886142c3cd801382e630746c68b768007510c00993db0006001400980f300630004345865f049a0152009c003003e00140b98aa5183a04c45bb94ab04963564414868b251620d42528773267209ec64b8747197e0f140098b2480071e6c001803102e6510c7ff4031803e000c014d4431671000e00f800326724a8a001c005001a092c1a8875902e6000400e830d0d1600a41128ba9105e565c40a88cf093a0a1c337800308de11cc17a402982e64f6a00fc00b288600140148107003e00c4502879b13f900c600f803116821e8499c81e68063197c99c80fe805b510c5a0402ba8862e0a014c00500e6001411488c7106602a200fc0050c3e1a44114803d015614842928527049608a43b083190c3e10842a28339020620a441b820d01bd00463598000800b001472e801102e60292008c9391c96510c01580290dba004400f8875161e141c55e824b005a22f446388b7102e33e45168288805b002400f8875161e187c0088aeb02ee141c31f402b801221d400f8b0f0c3e004457581770a0e18fc0048875003e2c3c0089443157a1d8412580290c3e2bac0bb8507000a22f44628835116e224c763866d158611cc3f189b309524c52014c01f10ea510c08c401f8f360012008c0050f36004443a93f7023100463588d9b000a1b7498a93f70ee64a7c6a582430e8e4ce424b892b0a1200ec05d804100ba186c0438f790f3618944fc4005802228ac008801d15a2001452a8ad30c3e1a4477988bd116e007c56b8d9b0d622b640a1802d0cd6020404d401f95a6001452a8011003a2b4477988c7102e1a442db8301050a510c04d401d82e61abc00040118022025c56840118012091c00280670c76341c0bb823d0022007400090fd039211149b486db1e59007600886a51c9500465698ad90012187c123806702ee00146838647117a22dc0068010802f115c02540119f26510c557400595b2025c00286b715a50016568800d28862abc67c88cb11a21edc2488abf052e235c56a4003817602fc07b8001000a0684a218cdf120234e400186af0d42020c1c982f1177a00340088a8104b63e92008c00901ee0e4c0068bbd0122005c12d91670a8e454a001c009000200140d080492886337c69c890101aa034c04884b9047a000c00880170d52183c0bb907721f23c147f3836709f6034200bc00901ee02441c98bbd001a44642a390fe8023019434581031eee3e447ad8f8b102605dc143803305ae07f47c6400581ee01940008011000a1aa435783930342510c00684b90c3e0004345801701a6007454195e9167d005e25c8303003e16dc0214005a88603dc3cb80090052035400080830122019434580d3003a2cfc5418017044a2ea4002882f102a0a1c125835d18423f9c0bb82a0803b0f3c0674017967e2a0c1128fed2b2e0d7486540118012024400081a12886035400880171f7640740e0801d0c1e020c7a090ef0552064c01c87991a79007600081a10d5e08f402f90ee802f002404880010d16005c35486af072612e43ac800d00562a543048521003900ae0068759000202c4345857d0af2147c2e9801d8f2e1e540698905015603c453440178012001404883670c1e13ec00b854705fa3ee200bcfb52032034479c40058012024400080b1091a34e40238367000a117454a40118012428c7bd8547213a12345ca82db20ea096c841400180a21e5c0d08e4b001201441768051006e000401580510f3612943b9812f0eca14840558c2080033d3c0088045002e068411e805128860c54a3e80010f0e1e2436986530e1e0e2c05d80bf2a6e06ec3cd8bdf143e2a0c610807b001a3c7a000c0092886005c0d0823d062a51f43b98743008a0c340288655082a00c400081830a421e6c004818315ae03f450f4001a8861724a8d800107ca00bc46f4011802247d47a740119e9e002400b81a115be060c11e830d2886129418a918f28fa020c0088e17020e0072022c03700a100ae028802b006f1e6c01b402b9742007401580531836510c00b822101f220a441a8053184209ec0178051001a2f7c41788d50dc20a5c6128d67034a3d3a015c01d001200ac0c18051288600547a7879b094a0c540c28b3f143e050c610802f020e100a015c08d0029005e02887970056005c2838a2b0d2201443cd8c2080572e84022801500120684015801700a2510ca3d805300ce2b5c59f8c21184a0c643ae850b04f6188c922883729fa04ba015c01700a2014c02c8797005501163cb8050805700ac1e29443005e306c022831518410116004947b184a510c59f806700a200342858623248a19643d4843b085604bc20a8bdf193e148407e84a100890166029801700a21e5c283869100af28ac61040538f360142015c0512886068401583cf157613e43498a2b157100ae0d08ad7048e1a4c5158ad2802f068400b8e4a803b0684725401780b20144a2180170f2e00ba00bc059078a) (ReplayFast.packedGroup 5 0x24222800d00ce05dc0038003001e21d4607400f90ea000c6ed40078012019c6098025000d00360018c1710ea0052003c4fb23cd000ea21800f000e007c59c824b00061dfc06b8b252b2e3642001c009000e019c00b800f003e000c0068b390046303432f824b0026160c0978d9b1ed9008e8c3819a802f000c0068007003e003c59c824b0cbe066c00980172672366c60e9597181a1fbc2eb916280270044acb81fb230e4a8a007c00900060034003806702e60074046800f2886565c59f824b03f6094401280331825003ea218003001a023400e800f02763dca007c0070006003400785c9004d003e004817300020234370801d0782019c1a8824b2b2e07ec1288025009e456c2a3914f0ca2081c72f847322a900360078003005200140038013001200340b9800101620074125835100ce197c0118865052e1c3c8b38367025e1e5c0048067143e309407a8623021620a2011c00902e6092c3b080670f2e287c0fb810705a9004e004800f02e600043458003003a00a41258761000e019c0028a210be230a407a843f105e20c46138879119e224c14b801317321b9c011868317c2126c1b480b509a5003e003801f183a002400f8007000a00a40338a19020e000c3b0824b05aa03d4414882f119e20c4449816700120c641a880670cbe307400680311b36003c1b6852b0c463062018c24b0ec2142c0094029800e007c014800702e6510c8a6402fa88627f2003c031000e00bc3cd8173105900c60048003288600bc3cd8173003a0234acb8031049607ec128879f019a030c8ad403389f6456a018c79f005e510c3cd8173170500be3cd802f000e007c99c8a46805f007c9514007800e001400194430f3e09dc00480010162060c0838761049603d412782d5105200bc14b8cd70c463434085922e802719ac33787390a9611942a640078012060c00281070006007c0b9879b28862ddc18c8761049603d416a8829078e2c9441a8035000e32fc1eb87150c460a5c66740078012060c07a88310ffa05cc08381111e7a325c0758d9b09f60422001c003000a004c0199443000e00c44fe824d143d00c6019801300021a2c0028d8d000e000ca21879b1409001e004803328860014112801300021a2c00f8183020e02a44178815006212e424e824b000d00c60048005006608940c18107015220bc40a944300260004345801d00620bfc909879b01f500c600480050066060ca218013006e00c45a04037844a041c054882f119e00043458759001a1e5c59f8319049657a40d4866f0e7211a407e4033a7b6004e00f817324fe007c0018173000a510c00986b100660e3417f822502e6))) (q (ReplayFast.packedGroup 4 0x2e84352800c80270014008c1070031003e00a8007000621d41bc400d8f3e0132003c005001a001c008800f0eca1dcc004822900ce1a2c35286a902ee041450f887701d22e5a007c00d0022001c0018c21002e004c358800e802f00240018011184200140068229000e019c2e788771726036441788c3002e05dc283938f0242029c53f401798461b6c1aa8799181d004e0018c230f32352c607401180121c6c000800d00ce0044009817680230024002800d04521c6c000868b000e019c00184790c8e231c41980110d522e4c43b8a1b020e02a2008c005001a001c38d80010d1608a432388c71066004400d8017001208a403390f501520404083923d005d005e004871b0022006c00680010d1600141148647118e20cc40f8479000e1324033830d047a02a4083801714da21dc4f440178012019c18082b121b641c427d8cfa800f002400680070e3600043458067002e05dc00282290c8e231c419879721ea00b200bc71b0002004e00186a90191001e001800700ae001c0068013002e1d9494240178006434a009c00900ce000c0028a2b18422f6c6cd93f7083e04bc59d852101fa4ce450d4007801200340338003000a05dc003801300023084345801b020a4ee450f4013a672003443a800f8012019c0bb8003000a286c2838104800f) (q (ReplayFast.packedGroup 3 0x3600587a10019003e03280011456003c0018013097e1e6c009c0030342002c003800f00d500460058ccb00423352007c947000100360d0800680070684001400b803a00060d08003001605cc00086a1001a09fc610400d801605cc00086a100061e7c064400b801a21d400a800b000a001c00780010d161e6c3cf8f4f281e4f6c01f802a801f0004345879b0f3e493caf1802a801b001c001800d0f360022006c00b000a001c0019443001a332c5be8177063237dc1148507070a20bc08f8cd311862aa43bd92fd20b631a2006c79b000d002e0028007001e002c006801100061472004c0091901003600780070026) (ReplayFast.packedGroup 1 0x1a10002002c0034001800228ac001879b0016003400780010012332c66081a1000a004435893f703c2352c5be852118d2107c07e93391499)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41048 : (runProg 6 (evenMask 217) (s41048,get4 s41048 0) p41048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h84 h85 h96 h99 h104 h108 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s41048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,Z7239,(R u1 Z3 1)⟩,⟨(R u76 Z795 76),Z4959,(R Z7831 u99 99),(R u76 Z795 76)⟩,⟨(R u1 Z1663 1),(R Z5625 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z6726 u104 104),Z2459,Z2459⟩⟩,⟨⟨Z270,Z3690,Z7413,Z270⟩,⟨(R u20 Z990 20),(R Z5243 u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,(R Z5782 u127 127),Z1834,Z1834⟩,⟨(R Z2660 u99 99),Z6846,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z440,Z3875,(R (R Z7547 u99 99) u104 104),Z440⟩,⟨(R u20 Z1195 20),(R Z5402 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1996 7),Z6040,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2849,Z6948,Z2849,Z2849⟩⟩,⟨⟨(R Z646 u69 69),(R Z4447 u96 96),(R Z7705 u99 99),(R Z646 u69 69)⟩,⟨Z1391,(R Z5505 u127 127),Z1391,Z1391⟩,⟨(R Z2241 u99 99),(R Z6376 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3197 126),(R Z7077 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3545,Z7264,(R u65 Z25 65)⟩,⟨Z864,(R (R Z4990 u96 96) u127 127),Z864,Z864⟩,⟨Z1732,(R Z5644 u96 96),Z1732,Z1732⟩,⟨(R u57 Z2512 57),Z6754,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z312 7),Z3732,(R Z7456 u104 104),(R u7 Z312 7)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5297 u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨Z1879,Z5818,Z1879,Z1879⟩,⟨(R u124 Z2694 124),(R Z6867 u99 99),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4202 u96 96),Z7579,(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5424,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z6128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2887 64),Z6982,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z681,(R Z4551 u127 127),Z7738,Z681⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),Z5538,(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6448,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7103 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3583,Z7307,(R u65 Z62 65)⟩,⟨(R Z914 u84 84),Z5038,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1757,Z5683,Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z6795,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3778,Z7491,Z334⟩,⟨(R u85 Z1110 85),Z5333,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R Z1920 u69 69),(R Z5846 u127 127),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2745 u21 21) u61 61),Z6891,(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨Z545,Z4303,(R Z7598 u99 99),Z545⟩,⟨Z1322,(R (R Z5442 u96 96) u127 127),Z1322,Z1322⟩,⟨Z2138,(R Z6216 u104 104),Z2138,Z2138⟩,⟨(R u121 Z2954 121),(R Z7005 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R Z7760 u104 104),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),(R Z5585 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2382 126),Z6580,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,Z7146,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,Z7368,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z974 20),Z5208,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1818,Z5735,Z1818,Z1818⟩,⟨Z2619,(R Z6814 u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z368 71),Z3818,Z7522,(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5359,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1969,Z5972,Z1969,Z1969⟩,⟨(R u126 Z2816 126),Z6924,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4371 u96 96),(R Z7626 u104 104),(R (R u76 Z598 76) u108 108)⟩,⟨Z1365,Z5476,Z1365,Z1365⟩,⟨Z2189,Z6288,Z2189,Z2189⟩,⟨(R u57 Z3033 57),(R Z7048 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4726 u127 127),(R (R Z7798 u99 99) u104 104),(R u71 Z748 71)⟩,⟨Z1591,(R (R Z5607 u96 96) u127 127),Z1591,Z1591⟩,⟨Z2423,Z6672,Z2423,Z2423⟩,⟨Z3420,Z7204,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,Z7245,(R u1 Z9 1)⟩,⟨Z811,Z4972,(R (R Z7843 u104 104) u108 108),Z811⟩,⟨(R u65 Z1692 65),(R Z5629 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2464 64),Z6734,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z289,Z3696,(R Z7419 u108 108),Z289⟩,⟨(R u20 Z995 20),Z5261,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1838,(R Z5795 u127 127),Z1838,Z1838⟩,⟨(R Z2665 u99 99),(R Z6851 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z460,Z4059,Z7554,Z460⟩,⟨Z1224,(R Z5407 u127 127),Z1224,Z1224⟩,⟨(R u71 Z2023 71),Z6060,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2855,Z6953,Z2855,Z2855⟩⟩,⟨⟨(R Z651 u69 69),(R Z4457 u96 96),(R (R Z7714 u99 99) u108 108),(R Z651 u69 69)⟩,⟨Z1395,(R Z5511 u96 96),Z1395,Z1395⟩,⟨Z2253,Z6396,Z2253,Z2253⟩,⟨(R u126 Z3208 126),Z7084,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7274 u99 99) u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z879 20),Z5005,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1740,(R (R Z5651 u96 96) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2538 121),Z6764,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3739,(R Z7463 u104 104),(R u7 Z317 7)⟩,⟨Z1088,(R Z5306 u127 127),Z1088,Z1088⟩,⟨Z1894,Z5824,Z1894,Z1894⟩,⟨(R u124 Z2700 124),(R Z6875 u104 104),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z514 u12 12),Z4231,(R Z7584 u108 108),(R Z514 u12 12)⟩,⟨(R u121 Z1276 121),Z5428,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z6156 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2908,(R Z6988 u108 108),Z2908,Z2908⟩⟩,⟨⟨Z692,Z4575,(R Z7743 u104 104),Z692⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨Z2328,Z6512,Z2328,Z2328⟩,⟨Z3321,(R Z7121 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,Z7323,(R u65 Z66 65)⟩,⟨(R u20 Z919 20),Z5047,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1761,Z5689,Z1761,Z1761⟩,⟨Z2589,(R Z6799 u99 99),Z2589,Z2589⟩⟩,⟨⟨(R u7 Z338 7),Z3784,(R Z7496 u104 104),(R u7 Z338 7)⟩,⟨Z1115,(R Z5342 u96 96),Z1115,Z1115⟩,⟨Z1924,Z5854,Z1924,Z1924⟩,⟨(R u85 Z2758 85),Z6895,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4319 u96 96),Z7603,(R u76 Z577 76)⟩,⟨(R Z1337 u122 122),Z5456,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6236,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),(R (R Z7018 u99 99) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4651,(R Z7764 u108 108),(R u7 Z719 7)⟩,⟨Z1555,(R Z5590 u96 96),Z1555,Z1555⟩,⟨(R u126 Z2390 126),Z6596,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3376,(R (R Z7154 u99 99) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3649,(R (R Z7388 u104 104) u108 108),(R Z163 u12 12)⟩,⟨(R u20 Z978 20),Z5219,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1822,(R Z5746 u127 127),Z1822,Z1822⟩,⟨Z2634,Z6831,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z392 1),Z3825,Z7529,(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5375,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u104 104),Z5992,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2826,(R Z6928 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z609,(R Z4419 u127 127),Z7688,Z609⟩,⟨Z1372,(R Z5487 u127 127),Z1372,Z1372⟩,⟨Z2196,Z6308,Z2196,Z2196⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7055,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z758,(R Z4924 u96 96),(R Z7809 u104 104),Z758⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5611 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2429,(R Z6692 u108 108),Z2429,Z2429⟩,⟨Z3427,(R Z7208 u99 99),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R Z7253 u108 108),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z843 65) 85),(R Z4981 u96 96),(R Z7849 u108 108),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u65 Z1704 65),(R Z5634 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,(R Z6741 u99 99),Z2484,Z2484⟩⟩,⟨⟨(R Z295 u69 69),Z3712,(R Z7440 u108 108),(R Z295 u69 69)⟩,⟨(R u85 Z1053 85),Z5274,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z5799,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨(R u20 Z2670 20),(R Z6856 u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u76 Z469 76),Z4082,(R Z7558 u104 104),(R u76 Z469 76)⟩,⟨(R Z1232 u96 96),(R Z5414 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2041,(R Z6084 u104 104),Z2041,Z2041⟩,⟨(R Z2873 u127 127),Z6958,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z657,(R (R Z4467 u96 96) u127 127),(R (R Z7723 u104 104) u108 108),Z657⟩,⟨(R (R Z1417 u12 12) u60 60),(R Z5515 u96 96),(R (R Z1417 u12 12) u60 60),(R (R Z1417 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6416,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u64 Z3221 64),(R Z7091 u108 108),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z7293,(R u1 Z37 1)⟩,⟨Z899,Z5022,Z899,Z899⟩,⟨Z1746,Z5657,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z6770,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3753,(R (R Z7470 u99 99) u108 108),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5315,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,(R Z5831 u127 127),Z1902,Z1902⟩,⟨(R u124 Z2709 124),(R Z6879 u108 108),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨Z519,Z4254,Z7589,Z519⟩,⟨Z1282,(R Z5433 u96 96),Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z6176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2926 u128 128),Z6995,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z699,(R Z4587 u127 127),(R (R Z7749 u99 99) u104 104),Z699⟩,⟨(R u85 Z1487 85),Z5567,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2336,Z6536,Z2336,Z2336⟩,⟨Z3325,(R Z7132 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3610,(R Z7349 u108 108),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),(R Z5055 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1766,(R Z5701 u127 127),Z1766,Z1766⟩,⟨Z2602,Z6804,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z342 7),Z3792,Z7512,(R u7 Z342 7)⟩,⟨Z1121,(R Z5346 u96 96),Z1121,Z1121⟩,⟨Z1937,(R Z5861 u127 127),Z1937,Z1937⟩,⟨(R u126 Z2800 126),Z6899,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4343,(R Z7608 u108 108),(R u76 Z584 76)⟩,⟨Z1341,Z5461,Z1341,Z1341⟩,⟨Z2167,Z6256,Z2167,Z2167⟩,⟨(R u121 Z2962 121),Z7026,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4671 u127 127),(R Z7771 u104 104),(R u7 Z725 7)⟩,⟨Z1563,(R Z5594 u96 96),Z1563,Z1563⟩,⟨Z2396,(R (R Z6636 u99 99) u104 104),Z2396,Z2396⟩,⟨Z3385,(R Z7164 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3663,Z7400,(R Z190 u84 84)⟩,⟨(R u20 Z982 20),(R Z5235 u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1826,Z5758,Z1826,Z1826⟩,⟨Z2639,(R Z6835 u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z421 65),Z3835,Z7537,(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5389 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,Z6933,Z2834,Z2834⟩⟩,⟨⟨Z625,(R Z4431 u96 96),(R Z7693 u108 108),Z625⟩,⟨Z1378,(R Z5493 u127 127),Z1378,Z1378⟩,⟨Z2210,Z6328,Z2210,Z2210⟩,⟨(R u124 Z3106 124),(R Z7063 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4939 u96 96),(R (R Z7818 u99 99) u104 104),(R Z780 u12 12)⟩,⟨Z1612,(R (R Z5616 u96 96) u127 127),Z1612,Z1612⟩,⟨Z2440,Z6712,Z2440,Z2440⟩,⟨Z3445,Z7217,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7257,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4985 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5639 u96 96),Z1723,Z1723⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6747,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z3722,(R Z7449 u108 108),(R u7 Z304 7)⟩,⟨(R u85 Z1064 85),(R Z5291 u127 127),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5810 u127 127),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u20 Z2682 20),(R Z6863 u99 99),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u76 Z478 76),Z4110,(R Z7563 u108 108),(R u76 Z478 76)⟩,⟨(R u57 Z1239 57),Z5420,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z6108,Z2053,Z2053⟩,⟨(R Z2877 u127 127),(R Z6966 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4511 u127 127),Z7733,(R (R Z677 u30 30) u46 46)⟩,⟨Z1447,(R (R Z5520 u96 96) u127 127),Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6432 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7096,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R Z7300 u99 99),(R u1 Z41 1)⟩,⟨Z910,Z5031,Z910,Z910⟩,⟨Z1753,Z5668,Z1753,Z1753⟩,⟨Z2556,(R Z6786 u99 99),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z330 71),Z3763,(R Z7484 u108 108),(R u71 Z330 71)⟩,⟨(R u85 Z1106 85),Z5322,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1911,Z5838,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6886,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z525 76),Z4271,(R Z7593 u108 108),(R u76 Z525 76)⟩,⟨(R Z1312 u58 58),(R Z5437 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u121 Z2126 121),Z6196,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7001,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z703,Z4603,(R Z7753 u99 99),Z703⟩,⟨(R u126 Z1535 126),Z5578,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2346,(R Z6556 u108 108),Z2346,Z2346⟩,⟨Z3351,(R Z7140 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,Z7360,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5199,Z969,Z969⟩,⟨Z1787,Z5718,Z1787,Z1787⟩,⟨(R Z2610 u122 122),Z6810,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3805,(R Z7517 u104 104),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5351 u96 96) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1955,Z5956,Z1955,Z1955⟩,⟨(R u126 Z2809 126),(R Z6913 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4359,(R Z7616 u99 99),(R (R u76 Z594 76) u108 108)⟩,⟨Z1348,Z5469,Z1348,Z1348⟩,⟨(R (R Z2185 u108 108) u122 122),Z6272,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u57 Z3029 57),Z7035,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4691 u127 127),(R Z7779 u99 99),(R u71 Z740 71)⟩,⟨Z1571,(R Z5602 u96 96),Z1571,Z1571⟩,⟨Z2407,(R Z6656 u104 104),Z2407,Z2407⟩,⟨Z3412,Z7178,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z247,Z3675,(R Z7404 u99 99),Z247⟩,⟨(R u20 Z986 20),(R Z5239 u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1830,Z5769,Z1830,Z1830⟩,⟨Z2646,Z6840,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R Z7542 u108 108),(R u65 Z428 65)⟩,⟨(R u20 Z1183 20),Z5397,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1990 7),Z6024,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2839,(R Z6941 u104 104),Z2839,Z2839⟩⟩,⟨⟨Z635,(R Z4441 u96 96),Z7697,Z635⟩,⟨Z1387,Z5499,Z1387,Z1387⟩,⟨(R (R Z2237 u99 99) u108 108),Z6348,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),Z7069,(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z784 u12 12),(R Z4951 u127 127),(R (R Z7824 u99 99) u104 104),(R Z784 u12 12)⟩,⟨(R u64 Z1616 64),(R Z5620 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R Z2451 u127 127),Z6717,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,(R Z7223 u108 108),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R Z7241 u99 99),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),Z4963,(R (R Z7833 u104 104) u108 108),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R Z5626 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z6727 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z271,Z3691,Z7414,Z271⟩,⟨(R u20 Z991 20),(R Z5244 u96 96),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1835,(R Z5785 u127 127),Z1835,Z1835⟩,⟨(R Z2662 u99 99),Z6847,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z450,Z3881,(R (R Z7548 u99 99) u108 108),Z450⟩,⟨(R u20 Z1200 20),Z5403,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u7 Z1997 7),Z6044,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2850,Z6950,Z2850,Z2850⟩⟩,⟨⟨(R Z647 u69 69),(R Z4450 u96 96),(R Z7707 u104 104),(R Z647 u69 69)⟩,⟨Z1392,(R Z5507 u127 127),Z1392,Z1392⟩,⟨Z2243,Z6380,Z2243,Z2243⟩,⟨(R u126 Z3198 126),(R Z7078 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7265 u99 99),(R u65 Z26 65)⟩,⟨(R u20 Z866 20),Z4996,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1734,(R (R Z5646 u96 96) u127 127),Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6757 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3733,(R Z7457 u108 108),(R u7 Z314 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5300,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨Z1885,Z5819,Z1885,Z1885⟩,⟨Z2695,(R Z6869 u104 104),Z2695,Z2695⟩⟩,⟨⟨Z483,(R Z4203 u96 96),(R Z7581 u99 99),Z483⟩,⟨(R u121 Z1270 121),Z5425,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z6136,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,(R Z6985 u99 99),Z2888,Z2888⟩⟩,⟨⟨Z683,Z4554,Z7740,Z683⟩,⟨(R u85 Z1475 85),(R Z5541 u127 127),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2323,Z6496,Z2323,Z2323⟩,⟨Z3317,Z7105,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7309,(R u65 Z63 65)⟩,⟨Z915,Z5039,Z915,Z915⟩,⟨Z1758,(R Z5686 u127 127),Z1758,Z1758⟩,⟨(R Z2584 u58 58),Z6796,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3780,Z7492,(R u7 Z335 7)⟩,⟨(R u85 Z1112 85),(R Z5339 u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1921 u69 69),(R Z5849 u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u85 Z2749 85),Z6892,(R u85 Z2749 85),(R u85 Z2749 85)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4311 u127 127),(R Z7600 u104 104),(R u76 Z573 76)⟩,⟨Z1328,Z5447,Z1328,Z1328⟩,⟨Z2140,(R Z6220 u108 108),Z2140,Z2140⟩,⟨(R u121 Z2955 121),(R Z7011 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4635,(R Z7761 u104 104),(R u7 Z713 7)⟩,⟨(R Z1547 u96 96),(R Z5587 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u126 Z2384 126),(R Z6584 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3372,(R Z7147 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3644,(R (R Z7378 u99 99) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z975 20),(R Z5209 u96 96),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1819,(R Z5737 u127 127),Z1819,Z1819⟩,⟨Z2620,Z6816,Z2620,Z2620⟩⟩,⟨⟨(R Z386 u104 104),Z3821,(R Z7524 u99 99),(R Z386 u104 104)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5362 u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z1971 u104 104),Z5976,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),(R Z6925 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z599,Z4382,(R Z7627 u108 108),Z599⟩,⟨Z1367,(R Z5480 u127 127),Z1367,Z1367⟩,⟨Z2191,Z6292,Z2191,Z2191⟩,⟨(R u57 Z3034 57),(R Z7049 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4727 u127 127),(R (R Z7799 u99 99) u108 108),(R u71 Z749 71)⟩,⟨(R Z1600 u96 96),(R Z5608 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2425,(R Z6680 u104 104),Z2425,Z2425⟩,⟨Z3422,Z7205,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3477,Z7247,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R Z4978 u127 127),(R (R Z7844 u104 104) u108 108),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5631 u96 96) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u64 Z2471 64),Z6735,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z291,Z3707,Z7434,Z291⟩,⟨(R u20 Z996 20),Z5263,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1842,Z5796,Z1842,Z1842⟩,⟨Z2666,(R Z6852 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R Z461 u12 12),Z4067,Z7555,(R Z461 u12 12)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5408,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6068,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2857,(R Z6954 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z652,(R Z4458 u96 96),(R Z7715 u99 99),Z652⟩,⟨(R u20 Z1396 20),(R Z5512 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2264 u12 12),Z6400,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3209 126),Z7087,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3564,(R Z7276 u99 99),(R u65 Z33 65)⟩,⟨Z882,Z5007,Z882,Z882⟩,⟨Z1741,Z5653,Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z6765,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3741,(R Z7464 u108 108),(R u71 Z319 71)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5309 u127 127),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z1897,(R Z5827 u127 127),Z1897,Z1897⟩,⟨(R u124 Z2703 124),(R Z6876 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R Z515 u12 12),Z4239,Z7586,(R Z515 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5430 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z6160,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2911,Z6992,Z2911,Z2911⟩⟩,⟨⟨Z693,Z4578,(R Z7744 u108 108),Z693⟩,⟨(R u85 Z1481 85),(R Z5558 u127 127),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2330,(R Z6516 u104 104),Z2330,Z2330⟩,⟨Z3322,(R Z7123 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R Z7327 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z926 20),Z5048,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1762,(R Z5692 u127 127),Z1762,Z1762⟩,⟨Z2596,Z6800,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z339 7),Z3786,(R Z7497 u108 108),(R u7 Z339 7)⟩,⟨Z1116,(R Z5343 u96 96),Z1116,Z1116⟩,⟨Z1925,(R Z5856 u127 127),Z1925,Z1925⟩,⟨(R u85 Z2761 85),(R Z6896 u104 104),(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨(R u76 Z578 76),Z4322,Z7604,(R u76 Z578 76)⟩,⟨(R Z1338 u122 122),Z5458,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6240,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),(R Z7019 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4659,(R Z7765 u108 108),(R u7 Z720 7)⟩,⟨Z1557,(R Z5591 u96 96),Z1557,Z1557⟩,⟨(R u126 Z2391 126),Z6600,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,(R Z7155 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3651,(R Z7392 u108 108),(R u76 Z178 76)⟩,⟨(R u20 Z979 20),(R Z5221 u127 127),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1823,(R Z5749 u127 127),Z1823,Z1823⟩,⟨Z2635,(R Z6832 u99 99),Z2635,Z2635⟩⟩,⟨⟨(R u1 Z398 1),Z3827,Z7530,(R u1 Z398 1)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5381 u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z1975,Z5996,Z1975,Z1975⟩,⟨Z2827,Z6930,Z2827,Z2827⟩⟩,⟨⟨Z615,(R Z4422 u96 96),Z7689,Z615⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨Z2198,Z6312,Z2198,Z2198⟩,⟨(R u121 Z3058 121),Z7059,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z761,Z4931,(R Z7810 u104 104),Z761⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5612 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2432,(R Z6700 u108 108),Z2432,Z2432⟩,⟨Z3430,(R Z7210 u104 104),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3509,Z7254,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4982 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u99 99),(R Z5635 u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R Z6743 u104 104),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R Z296 u69 69),Z3713,Z7444,(R Z296 u69 69)⟩,⟨(R u85 Z1054 85),Z5279,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5801 u127 127),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u20 Z2673 20),(R Z6858 u104 104),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u76 Z470 76),Z4086,(R Z7559 u104 104),(R u76 Z470 76)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5416 u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2042,Z6092,Z2042,Z2042⟩,⟨Z2874,Z6961,Z2874,Z2874⟩⟩,⟨⟨Z663,Z4487,(R Z7727 u108 108),Z663⟩,⟨(R u124 Z1424 124),(R Z5516 u96 96),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6420,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3231,Z7092,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7294,(R u1 Z38 1)⟩,⟨Z907,Z5026,Z907,Z907⟩,⟨Z1749,Z5659,Z1749,Z1749⟩,⟨(R u121 Z2548 121),(R Z6772 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3754,(R (R Z7479 u104 104) u108 108),(R u71 Z327 71)⟩,⟨(R u85 Z1103 85),Z5319,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1903,Z5832,Z1903,Z1903⟩,⟨(R Z2715 u84 84),(R Z6880 u108 108),(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u76 Z520 76),Z4259,(R Z7590 u99 99),(R u76 Z520 76)⟩,⟨Z1288,(R Z5434 u96 96),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6180,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6996 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z700,Z4590,(R (R Z7750 u99 99) u108 108),Z700⟩,⟨(R u85 Z1490 85),(R Z5571 u127 127),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2342,(R Z6544 u99 99),Z2342,Z2342⟩,⟨Z3326,Z7135,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z7353,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z5193,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1770,(R Z5704 u127 127),Z1770,Z1770⟩,⟨Z2605,Z6807,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z343 7),Z3799,Z7513,(R u7 Z343 7)⟩,⟨Z1128,(R Z5347 u96 96),Z1128,Z1128⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5865 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2803 126),Z6900,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4347,Z7611,(R u76 Z586 76)⟩,⟨Z1342,(R Z5463 u127 127),Z1342,Z1342⟩,⟨Z2171,Z6260,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R (R Z7027 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4679,(R Z7772 u108 108),(R u71 Z733 71)⟩,⟨Z1566,(R Z5595 u96 96),Z1566,Z1566⟩,⟨Z2401,(R (R Z6640 u99 99) u108 108),Z2401,Z2401⟩,⟨Z3386,(R Z7165 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3665,Z7401,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z983 20),(R Z5236 u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1827,(R Z5760 u127 127),Z1827,Z1827⟩,⟨Z2640,Z6837,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R Z7539 u99 99),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5390,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z6012 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,Z6937,Z2836,Z2836⟩⟩,⟨⟨Z629,(R Z4434 u96 96),Z7694,Z629⟩,⟨Z1381,Z5495,Z1381,Z1381⟩,⟨Z2228,(R Z6332 u104 104),Z2228,Z2228⟩,⟨(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R Z7064 u108 108),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3118 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z781 u12 12),Z4945,(R Z7820 u99 99),(R Z781 u12 12)⟩,⟨(R u64 Z1613 64),(R Z5617 u96 96),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2448 u127 127),Z6713,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3446,Z7218,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R Z7258 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),(R Z4986 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R Z5640 u96 96),Z1724,Z1724⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),Z6750,(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z3725,Z7451,(R u7 Z305 7)⟩,⟨(R u85 Z1067 85),Z5292,(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1871,(R Z5813 u127 127),Z1871,Z1871⟩,⟨(R u20 Z2685 20),(R (R Z6864 u99 99) u104 104),(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u76 Z479 76),Z4111,Z7564,(R u76 Z479 76)⟩,⟨(R u57 Z1242 57),Z5421,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2054,Z6112,Z2054,Z2054⟩,⟨Z2878,(R Z6967 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4531,(R Z7734 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R Z5531 u127 127),(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6436 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7097,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3577,(R Z7302 u104 104),(R u1 Z42 1)⟩,⟨(R Z911 u84 84),(R Z5035 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1754,(R Z5671 u127 127),Z1754,Z1754⟩,⟨Z2560,(R Z6788 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z3773,(R Z7485 u108 108),(R u71 Z331 71)⟩,⟨(R u85 Z1107 85),Z5324,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1914,Z5839,Z1914,Z1914⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z6887,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z526 76),Z4291,Z7594,(R u76 Z526 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5438 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),(R Z7002 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z704,Z4607,(R Z7754 u104 104),Z704⟩,⟨(R u126 Z1536 126),(R Z5580 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2347,Z6560,Z2347,Z2347⟩,⟨Z3352,(R Z7141 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3635,(R Z7363 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z971 20),Z5201,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1788,Z5728,Z1788,Z1788⟩,⟨(R Z2611 u122 122),(R Z6811 u99 99),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3806,(R Z7518 u108 108),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5352,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5960,Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6918,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4366 u127 127),(R (R Z7623 u104 104) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1349,(R Z5472 u127 127),Z1349,Z1349⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6276 u104 104),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3030 57),Z7039,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4698,(R (R Z7787 u104 104) u108 108),(R u71 Z742 71)⟩,⟨Z1572,(R Z5603 u96 96),Z1572,Z1572⟩,⟨Z2408,(R Z6660 u108 108),Z2408,Z2408⟩,⟨Z3413,(R Z7197 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z267,Z3677,(R Z7406 u104 104),Z267⟩,⟨(R u20 Z987 20),(R Z5240 u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1831,Z5771,Z1831,Z1831⟩,⟨Z2648,(R Z6841 u99 99),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z430 65),Z3861,Z7543,(R u65 Z430 65)⟩,⟨(R u20 Z1187 20),Z5398,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1992 7),Z6028,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2842,(R Z6942 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z637,(R Z4442 u96 96),(R Z7698 u99 99),Z637⟩,⟨Z1388,Z5500,Z1388,Z1388⟩,⟨(R Z2238 u108 108),Z6352,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7073,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z785 76),Z4952,(R (R Z7825 u99 99) u104 104),(R u76 Z785 76)⟩,⟨Z1623,(R Z5621 u96 96),Z1623,Z1623⟩,⟨(R Z2452 u127 127),Z6718,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3455,Z7224,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R Z7243 u104 104),(R u1 Z5 1)⟩,⟨(R u76 Z802 76),(R Z4965 u127 127),(R Z7834 u104 104),(R u76 Z802 76)⟩,⟨(R u1 Z1672 1),(R Z5627 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2462 64),Z6732,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z272,Z3692,(R Z7416 u99 99),Z272⟩,⟨(R u20 Z992 20),(R (R Z5246 u96 96) u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1836,(R Z5787 u127 127),Z1836,Z1836⟩,⟨(R Z2663 u99 99),Z6848,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z457,Z3882,(R Z7549 u99 99),Z457⟩,⟨Z1206,Z5404,Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z6048,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,Z6951,Z2852,Z2852⟩⟩,⟨⟨(R Z649 u69 69),(R Z4451 u96 96),(R Z7708 u108 108),(R Z649 u69 69)⟩,⟨Z1393,(R Z5509 u96 96),Z1393,Z1393⟩,⟨Z2244,(R Z6384 u104 104),Z2244,Z2244⟩,⟨(R u126 Z3199 126),Z7080,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R Z7267 u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z875 20),Z4998,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1735,(R Z5647 u96 96),Z1735,Z1735⟩,⟨Z2530,(R Z6759 u104 104),Z2530,Z2530⟩⟩,⟨⟨(R u7 Z315 7),Z3737,Z7458,(R u7 Z315 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5302 u127 127),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1888,Z5820,Z1888,Z1888⟩,⟨(R u124 Z2697 124),(R Z6870 u108 108),(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z491,Z4211,Z7582,Z491⟩,⟨(R u121 Z1271 121),Z5426,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),Z6148,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z6986,Z2897,Z2897⟩⟩,⟨⟨Z685,Z4558,(R Z7741 u99 99),Z685⟩,⟨Z1476,Z5544,Z1476,Z1476⟩,⟨Z2325,Z6500,Z2325,Z2325⟩,⟨Z3318,Z7106,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7314,(R u65 Z64 65)⟩,⟨(R Z916 u84 84),(R Z5041 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1759,Z5687,Z1759,Z1759⟩,⟨(R (R Z2585 u54 54) u58 58),Z6797,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3782,(R Z7494 u99 99),(R u7 Z336 7)⟩,⟨Z1113,(R Z5340 u96 96),Z1113,Z1113⟩,⟨(R Z1922 u69 69),(R Z5851 u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u85 Z2755 85),Z6893,(R u85 Z2755 85),(R u85 Z2755 85)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4317 u96 96),(R Z7601 u108 108),(R u76 Z574 76)⟩,⟨Z1331,(R Z5453 u127 127),Z1331,Z1331⟩,⟨Z2145,Z6224,Z2145,Z2145⟩,⟨(R u121 Z2956 121),(R Z7012 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4639,(R Z7762 u104 104),(R u7 Z714 7)⟩,⟨Z1553,(R Z5588 u96 96),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z6588 u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,(R Z7148 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3645,(R (R Z7379 u99 99) u108 108),Z141⟩,⟨(R u20 Z976 20),Z5215,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1820,Z5739,Z1820,Z1820⟩,⟨Z2623,Z6829,Z2623,Z2623⟩⟩,⟨⟨Z387,Z3823,(R Z7526 u104 104),Z387⟩,⟨(R u71 Z1161 71),Z5369,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1972 u104 104),Z5980,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2821,Z6926,Z2821,Z2821⟩⟩,⟨⟨Z603,Z4386,(R Z7628 u108 108),Z603⟩,⟨Z1368,Z5481,Z1368,Z1368⟩,⟨Z2193,Z6296,Z2193,Z2193⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7050,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u71 Z751 71),Z4921,(R Z7801 u99 99),(R u71 Z751 71)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5609 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2426,(R Z6684 u104 104),Z2426,Z2426⟩,⟨Z3424,Z7206,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,Z7248,(R u1 Z13 1)⟩,⟨(R Z833 u21 21),(R Z4979 u96 96),(R (R Z7845 u104 104) u108 108),(R Z833 u21 21)⟩,⟨(R u65 Z1695 65),(R Z5632 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6737,Z2472,Z2472⟩⟩,⟨⟨Z293,Z3708,(R Z7437 u99 99),Z293⟩,⟨(R u85 Z1050 85),Z5264,(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨Z1860,Z5797,Z1860,Z1860⟩,⟨Z2667,Z6853,Z2667,Z2667⟩⟩,⟨⟨(R Z462 u12 12),(R Z4069 u96 96),Z7556,(R Z462 u12 12)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5409,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2031,(R Z6076 u99 99),Z2031,Z2031⟩,⟨Z2863,(R Z6955 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z653,(R Z4459 u96 96),(R Z7716 u99 99),Z653⟩,⟨(R u20 Z1399 20),(R Z5513 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6408,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z7088 u99 99),(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3566,(R (R Z7283 u104 104) u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,(R Z5011 u127 127),Z895,Z895⟩,⟨Z1743,Z5655,Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z6766,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3750,Z7465,(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u21 21) u30 30) u54 54),(R Z5311 u127 127),(R (R (R Z1100 u21 21) u30 30) u54 54),(R (R (R Z1100 u21 21) u30 30) u54 54)⟩,⟨Z1899,Z5828,Z1899,Z1899⟩,⟨Z2704,(R Z6877 u104 104),Z2704,Z2704⟩⟩,⟨⟨(R Z517 u12 12),Z4243,Z7587,(R Z517 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5431 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z6168,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2917,Z6993,Z2917,Z2917⟩⟩,⟨⟨Z695,Z4579,Z7746,Z695⟩,⟨(R u85 Z1484 85),Z5559,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2332,Z6524,Z2332,Z2332⟩,⟨Z3323,(R Z7124 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z7328 u108 108),(R u65 Z68 65)⟩,⟨Z943,(R Z5050 u127 127),Z943,Z943⟩,⟨Z1763,Z5694,Z1763,Z1763⟩,⟨Z2598,(R Z6801 u104 104),Z2598,Z2598⟩⟩,⟨⟨(R u7 Z340 7),Z3787,Z7498,(R u7 Z340 7)⟩,⟨Z1118,(R Z5344 u96 96),Z1118,Z1118⟩,⟨Z1928,Z5857,Z1928,Z1928⟩,⟨(R u85 Z2764 85),(R Z6897 u108 108),(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨(R u76 Z580 76),Z4331,(R Z7605 u99 99),(R u76 Z580 76)⟩,⟨(R Z1339 u122 122),Z5459,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6244,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z7024,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4663,Z7766,(R u7 Z722 7)⟩,⟨Z1558,(R Z5592 u96 96),Z1558,Z1558⟩,⟨(R u126 Z2393 126),Z6628,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3382,(R Z7158 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3656,Z7396,(R u76 Z182 76)⟩,⟨(R u20 Z980 20),(R Z5222 u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1824,(R Z5751 u127 127),Z1824,Z1824⟩,⟨Z2637,Z6833,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z415 65),Z3830,Z7533,(R u65 Z415 65)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5383,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z1976 u104 104),Z6000,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2830,Z6931,Z2830,Z2830⟩⟩,⟨⟨Z620,(R Z4427 u96 96),(R Z7690 u99 99),Z620⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨Z2204,Z6316,Z2204,Z2204⟩,⟨(R u121 Z3059 121),Z7060,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z774,Z4932,(R Z7812 u108 108),Z774⟩,⟨(R Z1605 u127 127),(R Z5613 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,Z6704,Z2434,Z2434⟩,⟨Z3441,(R Z7211 u108 108),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,Z7255,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4983 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R (R Z5637 u96 96) u127 127),Z1712,Z1712⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6744 u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u69 69),Z3715,(R Z7446 u99 99),(R Z297 u69 69)⟩,⟨(R u85 Z1056 85),Z5282,(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5804,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u20 Z2676 20),(R Z6859 u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z472,Z4099,(R Z7561 u108 108),Z472⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5418 u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2047,Z6100,Z2047,Z2047⟩,⟨(R Z2875 u127 127),Z6962,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4494,(R Z7728 u108 108),(R (R Z675 u30 30) u46 46)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5517 u96 96),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2295,(R Z6424 u99 99),Z2295,Z2295⟩,⟨(R Z3237 u61 61),Z7093,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7298,(R u1 Z39 1)⟩,⟨Z908,(R Z5028 u127 127),Z908,Z908⟩,⟨Z1750,(R Z5662 u127 127),Z1750,Z1750⟩,⟨(R u121 Z2550 121),(R Z6774 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3756,(R Z7481 u104 104),(R u71 Z328 71)⟩,⟨(R u85 Z1104 85),Z5320,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1905,(R Z5834 u127 127),Z1905,Z1905⟩,⟨Z2719,Z6884,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z522 76),(R Z4262 u96 96),Z7591,(R u76 Z522 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5435 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z6997 u108 108),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z701,Z4595,(R Z7751 u99 99),Z701⟩,⟨Z1496,(R Z5576 u127 127),Z1496,Z1496⟩,⟨Z2344,Z6548,Z2344,Z2344⟩,⟨Z3328,Z7137,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3620,(R Z7357 u104 104),Z88⟩,⟨(R Z967 u84 84),(R Z5195 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1773,(R Z5706 u127 127),Z1773,Z1773⟩,⟨(R Z2607 u122 122),Z6808,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3801,(R Z7515 u99 99),(R u7 Z344 7)⟩,⟨Z1129,(R Z5348 u96 96),Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5867 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),(R Z6910 u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z589 76),Z4350,(R (R Z7613 u99 99) u104 104),(R u76 Z589 76)⟩,⟨Z1346,Z5466,Z1346,Z1346⟩,⟨Z2180,Z6264,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7028 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z736 71),Z4682,(R (R Z7777 u99 99) u104 104),(R u71 Z736 71)⟩,⟨Z1568,(R (R Z5597 u96 96) u127 127),Z1568,Z1568⟩,⟨Z2402,(R Z6644 u99 99),Z2402,Z2402⟩,⟨Z3388,(R Z7166 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3670,Z7402,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z984 20),(R Z5237 u96 96),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1828,Z5761,Z1828,Z1828⟩,⟨Z2643,Z6838,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z424 65),Z3840,Z7540,(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),Z5391,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z6016 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,Z6938,Z2837,Z2837⟩⟩,⟨⟨Z631,(R Z4435 u96 96),Z7695,Z631⟩,⟨Z1384,Z5496,Z1384,Z1384⟩,⟨Z2234,Z6340,Z2234,Z2234⟩,⟨(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),Z7066,(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨Z782,Z4946,(R Z7822 u99 99),Z782⟩,⟨Z1614,(R Z5618 u96 96),Z1614,Z1614⟩,⟨Z2449,Z6715,Z2449,Z2449⟩,⟨Z3449,(R Z7220 u99 99),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3533,(R Z7261 u108 108),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z854 65) 85),(R Z4987 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1726,(R (R Z5642 u96 96) u127 127),Z1726,Z1726⟩,⟨Z2507,Z6751,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z306 7),Z3727,Z7453,(R u7 Z306 7)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5293,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1876,(R Z5815 u127 127),Z1876,Z1876⟩,⟨(R Z2687 u60 60),(R (R Z6865 u99 99) u108 108),(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4119 u127 127),Z7566,(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),Z5422,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2055,Z6116,Z2055,Z2055⟩,⟨Z2884,Z6968,Z2884,Z2884⟩⟩,⟨⟨Z679,Z4539,(R Z7736 u104 104),Z679⟩,⟨(R (R Z1470 u30 30) u61 61),Z5534,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6440,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7100 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R Z7303 u108 108),(R u1 Z43 1)⟩,⟨(R Z912 u84 84),Z5036,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1755,Z5673,Z1755,Z1755⟩,⟨Z2576,(R Z6789 u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z332 71),Z3775,Z7486,(R u71 Z332 71)⟩,⟨(R u85 Z1108 85),(R Z5326 u127 127),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1918,Z5840,Z1918,Z1918⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),Z6888,(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),Z4299,Z7595,(R u76 Z529 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5439 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2131,(R Z6208 u99 99),Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z7003,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z705,Z4610,Z7757,Z705⟩,⟨(R u126 Z1544 126),Z5581,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2377 126),Z6568,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3353,Z7143,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3637,(R Z7365 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z972 20),Z5205,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1790,(R Z5731 u127 127),Z1790,Z1790⟩,⟨(R Z2612 u122 122),Z6812,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z3808,Z7519,(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5356,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1959,Z5964,Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6919,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4367 u127 127),(R Z7624 u104 104),(R (R u76 Z596 76) u108 108)⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R Z2187 u122 122),(R Z6280 u108 108),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3031 57),Z7044,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4707 u127 127),(R Z7788 u104 104),(R u71 Z745 71)⟩,⟨Z1574,(R Z5604 u96 96),Z1574,Z1574⟩,⟨Z2413,Z6664,Z2413,Z2413⟩,⟨Z3415,(R Z7198 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z268,Z3679,(R Z7407 u108 108),Z268⟩,⟨(R u20 Z988 20),(R Z5241 u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1832,(R Z5773 u127 127),Z1832,Z1832⟩,⟨Z2652,(R Z6843 u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z431 65),Z3866,Z7544,(R u65 Z431 65)⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨(R u7 Z1993 7),Z6032,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2843,Z6944,Z2843,Z2843⟩⟩,⟨⟨Z641,(R Z4443 u96 96),(R Z7701 u108 108),Z641⟩,⟨Z1389,(R Z5502 u127 127),Z1389,Z1389⟩,⟨(R (R Z2239 u99 99) u108 108),Z6360,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7074,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z788,(R Z4953 u96 96),(R (R Z7827 u99 99) u108 108),Z788⟩,⟨(R u64 Z1626 64),(R Z5622 u96 96),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R Z2453 u127 127),Z6720,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3456,Z7226,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R Z7244 u108 108),(R u1 Z7 1)⟩,⟨(R Z808 u96 96),(R Z4966 u96 96),(R Z7837 u108 108),(R Z808 u96 96)⟩,⟨(R u1 Z1678 1),(R Z5628 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2463,Z6733,Z2463,Z2463⟩⟩,⟨⟨Z288,Z3694,(R Z7418 u104 104),Z288⟩,⟨(R u20 Z994 20),(R Z5257 u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1837,Z5792,Z1837,Z1837⟩,⟨(R Z2664 u99 99),(R Z6849 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z459,Z3886,(R Z7550 u99 99),Z459⟩,⟨Z1212,Z5405,Z1212,Z1212⟩,⟨(R u71 Z2019 71),Z6052,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2854,(R Z6952 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R Z650 u69 69),(R Z4455 u96 96),(R (R Z7713 u99 99) u104 104),(R Z650 u69 69)⟩,⟨Z1394,(R Z5510 u96 96),Z1394,Z1394⟩,⟨Z2247,Z6392,Z2247,Z2247⟩,⟨(R u126 Z3207 126),Z7082,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R (R Z7273 u99 99) u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z877 20),(R Z5001 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1739,(R (R Z5649 u96 96) u127 127),Z1739,Z1739⟩,⟨(R u121 Z2535 121),(R Z6760 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3738,(R Z7461 u99 99),(R u7 Z316 7)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨Z1893,(R Z5822 u127 127),Z1893,Z1893⟩,⟨Z2698,(R (R Z6874 u104 104) u108 108),Z2698,Z2698⟩⟩,⟨⟨Z493,Z4227,(R Z7583 u104 104),Z493⟩,⟨(R u121 Z1274 121),Z5427,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),(R Z6152 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2901 u54 54),(R Z6987 u104 104),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z689,Z4563,Z7742,Z689⟩,⟨(R u85 Z1478 85),(R Z5550 u127 127),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2326,(R Z6508 u99 99),Z2326,Z2326⟩,⟨Z3319,Z7119,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3593,Z7322,(R u65 Z65 65)⟩,⟨Z917,(R Z5046 u127 127),Z917,Z917⟩,⟨Z1760,Z5688,Z1760,Z1760⟩,⟨(R (R Z2586 u54 54) u58 58),Z6798,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3783,Z7495,(R u7 Z337 7)⟩,⟨Z1114,(R Z5341 u96 96),Z1114,Z1114⟩,⟨(R Z1923 u69 69),Z5853,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2757,(R Z6894 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z575 76),(R Z4318 u96 96),Z7602,(R u76 Z575 76)⟩,⟨(R Z1336 u122 122),Z5455,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨(R u121 Z2957 121),(R (R Z7017 u99 99) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4647 u127 127),(R Z7763 u108 108),(R u7 Z716 7)⟩,⟨Z1554,(R Z5589 u96 96),Z1554,Z1554⟩,⟨(R u126 Z2388 126),Z6592,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,(R (R Z7153 u99 99) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3647,(R Z7380 u99 99),(R u20 Z160 20)⟩,⟨(R u20 Z977 20),Z5216,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1821,(R Z5742 u127 127),Z1821,Z1821⟩,⟨Z2632,Z6830,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z3824,(R Z7527 u108 108),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5372 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u104 104),Z5988,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2825,(R Z6927 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z606,Z4411,(R Z7629 u108 108),Z606⟩,⟨Z1369,Z5483,Z1369,Z1369⟩,⟨Z2194,Z6300,Z2194,Z2194⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7054,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z754,Z4922,(R (R Z7808 u104 104) u108 108),Z754⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5610 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2428,(R Z6688 u104 104),Z2428,Z2428⟩,⟨Z3425,Z7207,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3503,(R Z7252 u104 104),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R Z4980 u96 96),(R Z7846 u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R Z5633 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2474 64),Z6739,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z294 u69 69),Z3710,(R Z7439 u104 104),(R Z294 u69 69)⟩,⟨(R u85 Z1051 85),(R Z5267 u127 127),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5798,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2669,Z6854,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z467 76),(R Z4071 u96 96),(R (R Z7557 u104 104) u108 108),(R u76 Z467 76)⟩,⟨(R Z1231 u84 84),(R Z5411 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2038,Z6080,Z2038,Z2038⟩,⟨(R Z2872 u127 127),Z6956,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z654,(R (R Z4466 u96 96) u127 127),(R Z7717 u99 99),Z654⟩,⟨(R u20 Z1405 20),(R Z5514 u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6412,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u64 Z3220 64),(R Z7090 u104 104),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R Z7288 u108 108),(R u1 Z36 1)⟩,⟨Z897,Z5014,Z897,Z897⟩,⟨Z1744,Z5656,Z1744,Z1744⟩,⟨(R u121 Z2544 121),Z6768,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3752,(R (R Z7469 u99 99) u104 104),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),(R Z5314 u96 96),(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨Z1900,Z5829,Z1900,Z1900⟩,⟨(R u124 Z2706 124),(R Z6878 u108 108),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4251 u127 127),Z7588,(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),(R Z5432 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z6994 u99 99),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z696,(R Z4586 u127 127),(R Z7748 u99 99),Z696⟩,⟨Z1485,(R Z5565 u127 127),Z1485,Z1485⟩,⟨Z2334,Z6532,Z2334,Z2334⟩,⟨Z3324,Z7126,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3609,Z7329,(R u65 Z69 65)⟩,⟨Z958,(R Z5053 u127 127),Z958,Z958⟩,⟨Z1764,(R Z5697 u127 127),Z1764,Z1764⟩,⟨Z2599,(R Z6802 u108 108),Z2599,Z2599⟩⟩,⟨⟨(R u7 Z341 7),Z3789,Z7499,(R u7 Z341 7)⟩,⟨Z1119,(R Z5345 u96 96),Z1119,Z1119⟩,⟨Z1931,(R Z5859 u127 127),Z1931,Z1931⟩,⟨Z2766,Z6898,Z2766,Z2766⟩⟩,⟨⟨(R u76 Z583 76),Z4334,(R Z7607 u104 104),(R u76 Z583 76)⟩,⟨(R Z1340 u122 122),Z5460,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6252,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7025,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4670 u127 127),(R Z7769 u99 99),(R u7 Z723 7)⟩,⟨Z1560,(R Z5593 u96 96),Z1560,Z1560⟩,⟨(R u126 Z2394 126),(R Z6632 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3384,(R (R Z7163 u104 104) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3661,Z7398,(R u76 Z185 76)⟩,⟨(R u20 Z981 20),(R Z5234 u127 127),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1825,Z5754,Z1825,Z1825⟩,⟨Z2638,(R Z6834 u104 104),Z2638,Z2638⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R Z7535 u108 108),(R u65 Z418 65)⟩,⟨(R u85 (R u71 Z1171 71) 85),Z5384,(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z1977,(R Z6004 u99 99),Z1977,Z1977⟩,⟨Z2832,Z6932,Z2832,Z2832⟩⟩,⟨⟨Z621,(R Z4429 u96 96),(R Z7692 u104 104),Z621⟩,⟨Z1376,Z5491,Z1376,Z1376⟩,⟨Z2207,(R Z6324 u99 99),Z2207,Z2207⟩,⟨(R u121 Z3060 121),(R Z7061 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z779 u12 12),Z4934,(R Z7813 u108 108),(R Z779 u12 12)⟩,⟨Z1611,(R Z5614 u96 96),Z1611,Z1611⟩,⟨Z2438,Z6708,Z2438,Z2438⟩,⟨Z3443,Z7216,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3515,Z7256,(R u1 Z18 1)⟩,⟨(R u85 (R u65 Z849 65) 85),(R Z4984 u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1713,(R Z5638 u96 96),Z1713,Z1713⟩,⟨(R (R Z2504 u104 104) u128 128),Z6746,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R Z298 u69 69),Z3716,(R Z7448 u104 104),(R Z298 u69 69)⟩,⟨(R u85 Z1058 85),(R Z5284 u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5806 u127 127),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨(R u20 Z2679 20),Z6861,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u76 Z477 76),Z4107,(R Z7562 u108 108),(R u76 Z477 76)⟩,⟨Z1235,Z5419,Z1235,Z1235⟩,⟨Z2052,Z6104,Z2052,Z2052⟩,⟨(R Z2876 u127 127),Z6965,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4510 u127 127),(R Z7729 u108 108),(R (R Z676 u30 30) u46 46)⟩,⟨(R u124 (R u76 Z1436 76) 124),(R Z5518 u96 96),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2310,Z6428,Z2310,Z2310⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7094,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,Z7299,(R u1 Z40 1)⟩,⟨Z909,Z5029,Z909,Z909⟩,⟨Z1752,Z5666,Z1752,Z1752⟩,⟨(R u121 Z2551 121),(R Z6775 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3757,(R Z7483 u108 108),(R u71 Z329 71)⟩,⟨(R u85 Z1105 85),Z5321,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1908,(R Z5836 u127 127),Z1908,Z1908⟩,⟨Z2731,Z6885,Z2731,Z2731⟩⟩,⟨⟨(R u76 Z523 76),(R Z4263 u96 96),(R Z7592 u104 104),(R u76 Z523 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5436 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z6192,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6999,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z702,Z4602,(R Z7752 u99 99),Z702⟩,⟨(R u126 Z1533 126),Z5577,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2345,(R Z6552 u104 104),Z2345,Z2345⟩,⟨Z3339,(R Z7138 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,Z7359,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),Z5196,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1779,Z5717,Z1779,Z1779⟩,⟨(R Z2608 u122 122),Z6809,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3803,Z7516,(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5349 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5870 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),(R Z6912 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4358,(R (R Z7614 u99 99) u108 108),(R u76 Z593 76)⟩,⟨Z1347,Z5468,Z1347,Z1347⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6268 u99 99),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3018,(R Z7031 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z739 71),Z4683,(R (R Z7778 u99 99) u108 108),(R u71 Z739 71)⟩,⟨Z1569,(R Z5601 u96 96),Z1569,Z1569⟩,⟨Z2404,(R Z6652 u99 99),Z2404,Z2404⟩,⟨Z3390,(R Z7167 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3674,Z7403,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z985 20),(R Z5238 u96 96),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1829,(R Z5767 u127 127),Z1829,Z1829⟩,⟨Z2644,Z6839,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R Z7541 u104 104),(R u65 Z427 65)⟩,⟨Z1182,(R Z5396 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2838,(R Z6939 u99 99),Z2838,Z2838⟩⟩,⟨⟨Z632,(R Z4439 u96 96),Z7696,Z632⟩,⟨Z1385,(R Z5498 u127 127),Z1385,Z1385⟩,⟨(R (R Z2236 u99 99) u108 108),Z6344,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u124 (R (R Z3121 u108 108) u122 122) 124),Z7068,(R u124 (R (R Z3121 u108 108) u122 122) 124),(R u124 (R (R Z3121 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z783 u12 12),Z4949,(R (R (R Z7823 u99 99) u104 104) u108 108),(R Z783 u12 12)⟩,⟨(R u64 Z1615 64),(R Z5619 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2450 u127 127),Z6716,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3451,(R Z7222 u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3534,Z7262,(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z856 65) 85),(R Z4988 u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1729,(R Z5643 u96 96),Z1729,Z1729⟩,⟨(R u57 Z2509 57),Z6753,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3729,(R Z7454 u99 99),(R u7 Z309 7)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5295,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨Z1877,Z5817,Z1877,Z1877⟩,⟨Z2693,(R Z6866 u99 99),Z2693,Z2693⟩⟩,⟨⟨(R u76 Z481 76),Z4191,Z7578,(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z5423,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨(R u64 Z2886 64),Z6970,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z680,Z4543,(R Z7737 u108 108),Z680⟩,⟨(R (R (R Z1471 u21 21) u30 30) u61 61),Z5537,(R (R (R Z1471 u21 21) u30 30) u61 61),(R (R (R Z1471 u21 21) u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6444,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7102 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z7305,(R u1 Z44 1)⟩,⟨(R Z913 u84 84),Z5037,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1756,(R Z5679 u127 127),Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z6793,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3776,Z7490,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u85 Z1109 85),(R Z5327 u96 96),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1919 u69 69),(R Z5842 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),Z6890,(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨Z531,Z4302,Z7596,Z531⟩,⟨Z1316,(R Z5440 u96 96),Z1316,Z1316⟩,⟨Z2136,Z6212,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7004 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4619 u127 127),(R (R Z7759 u104 104) u108 108),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),(R Z5583 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2380 126),(R Z6576 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3355,(R Z7145 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R Z7366 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z973 20),(R Z5207 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1791,Z5733,Z1791,Z1791⟩,⟨Z2613,(R Z6813 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z366 71),Z3809,Z7520,(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5357,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1968,Z5968,Z1968,Z1968⟩,⟨(R u126 Z2815 126),Z6923,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4370 u96 96),(R Z7625 u104 104),(R (R u76 Z597 76) u108 108)⟩,⟨Z1363,Z5475,Z1363,Z1363⟩,⟨(R (R Z2188 u108 108) u122 122),Z6284,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u57 Z3032 57),(R Z7046 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4711,(R Z7791 u108 108),(R u71 Z746 71)⟩,⟨Z1578,(R Z5605 u96 96),Z1578,Z1578⟩,⟨Z2422,Z6668,Z2422,Z2422⟩,⟨Z3417,Z7202,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z269,Z3689,Z7408,Z269⟩,⟨(R u20 Z989 20),(R Z5242 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1833,(R Z5778 u127 127),Z1833,Z1833⟩,⟨Z2657,(R Z6844 u108 108),Z2657,Z2657⟩⟩,⟨⟨Z436,Z3868,Z7545,Z436⟩,⟨(R u20 Z1193 20),Z5400,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1995 7),Z6036,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2848,Z6946,Z2848,Z2848⟩⟩,⟨⟨Z644,(R Z4446 u96 96),Z7703,Z644⟩,⟨Z1390,Z5503,Z1390,Z1390⟩,⟨(R (R Z2240 u99 99) u108 108),Z6368,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7075 u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z791 76),Z4955,(R (R Z7828 u99 99) u108 108),(R u76 Z791 76)⟩,⟨Z1659,(R (R Z5624 u96 96) u127 127),Z1659,Z1659⟩,⟨Z2454,(R Z6724 u99 99),Z2454,Z2454⟩,⟨Z3458,Z7238,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41048 ok41048)
