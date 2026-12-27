import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s27045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8412670155297269645356) (lf 90117) (lf 90117)) (node (lf 102816082665643) (lf 137998104920076) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709622509781) (lf 6124985642184786214924) (lf 123709622509781) (lf 123709622509781)) (lf 3277089)) (node (node (lf 42334217805837) (lf 8053653558) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550824107) (lf 134701314785312) (lf 12550824107) (lf 12550824107)) (node (lf 7181492323) (lf 8191048004439824875540) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 14295474325) (lf 1053967664244621384) (lf 14295474325) (lf 14295474325)) (node (lf 57729259970569) (lf 134705073340464) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411962027) (lf 972862187813339162) (lf 131407411962027) (lf 131407411962027)) (lf 112155286732811)) (node (node (lf 14966579351) (lf 1053962167626055770) (lf 14966579351) (lf 14966579351)) (node (lf 6107619411) (lf 8559964864919107715080) (lf 6107619411) (lf 6107619411)) (node (lf 8523800631) (lf 8191327237512327004198) (lf 8523800631) (lf 8523800631)) (lf 8043555121041219354652))) (node (node (node (lf 1335435) (lf 1035922480349102124) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1103473178103300116) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 7969687071156861091852) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 253963) (lf 1035951066443415606) (lf 253963) (lf 253963)) (node (lf 15235326147) (lf 1130494776941264932) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 8191102047635353419796) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 1777813) (lf 8486511192379956658252) (lf 1777813) (lf 1777813)) (node (lf 8634004080183119200394) (lf 1103509465343000646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 1044926379994693664) (lf 1957999) (lf 1957999)) (lf 9060728904)) (node (node (lf 12013838499) (lf 1053968765098475622) (lf 12013838499) (lf 12013838499)) (node (lf 1531272257522401300) (lf 972852292208558088) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 972886377069330480) (lf 1941725) (lf 1941725)) (lf 1053928081825644572))) (node (node (node (lf 10000343173) (lf 8053653556) (lf 10000343173) (lf 10000343173)) (node (lf 7449468971) (lf 1103472078725873686) (lf 7449468971) (lf 7449468971)) (node (lf 8265136760400524181660) (lf 7305658327697637818380) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3350935)) (node (node (lf 1695919) (lf 963872582892437562) (lf 1695919) (lf 1695919)) (node (lf 117111747289221) (lf 1103475378334548006) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 8191327227616722354196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375481)) (node (node (lf 6862900449933387776138) (lf 963886876946251860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15906480325) (lf 630578716770140168) (lf 15906480325) (lf 15906480325)) (node (lf 15973843176) (lf 882795691481890852) (lf 15973843176) (lf 15973843176)) (lf 117657073287254)) (node (node (lf 125355869642914) (lf 1130494775062216712) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106488855) (lf 7969741112153366380552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 8191327255104513048646) (lf 3260681) (lf 3260681)) (lf 981870489130188828))) (node (node (node (lf 1368199) (lf 123153356161076) (lf 1368199) (lf 1368199)) (node (lf 102266595197074) (lf 137999044313114) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008928926708973726) (lf 8560181039900245147660) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3440973)) (node (node (lf 10134659219) (lf 1026937269984591944) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821735768159698950) (lf 1130534359494672422) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 891795194289455126) (lf 66527500755017) (lf 66527500755017)) (lf 954848891969896476)) (node (node (lf 86321998758028) (lf 981902374967394390) (lf 86321998758028) (lf 86321998758028)) (node (lf 13893198023) (lf 7231790284410349322248) (lf 13893198023) (lf 13893198023)) (node (lf 2056419) (lf 891803990382477350) (lf 2056419) (lf 2056419)) (lf 125352782102539)) (node (node (lf 3288653861) (lf 1103512759717183496) (lf 3288653861) (lf 3288653861)) (node (lf 9076798002144061472918) (lf 8191237149027105013768) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211543) (lf 94566456131628)))) (node (node (node (node (lf 548875) (lf 963864886311043116) (lf 548875) (lf 548875)) (node (lf 129205167038635) (lf 1103492968776024076) (lf 129205167038635) (lf 129205167038635)) (node (lf 123159866687700) (lf 7305577262904345001996) (lf 123159866687700) (lf 123159866687700)) (lf 3522857)) (node (node (lf 112710479126669) (lf 112158642372662) (lf 112710479126669) (lf 112710479126669)) (node (lf 1532079) (lf 16844718112) (lf 1532079) (lf 1532079)) (node (lf 15369789603) (lf 891794094777696276) (lf 15369789603) (lf 15369789603)) (lf 3539291)) (node (node (lf 1237015) (lf 126452293746760) (lf 1237015) (lf 1237015)) (node (lf 12101532535098123534344) (lf 134706147213360) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9224444023324234301610) (lf 7453376403172240179226) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 9329115188)) (node (node (lf 10625756950164884652048) (lf 1026943868799320160) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295916691) (lf 693629112627183624) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 1044928579018031146) (lf 16577781975) (lf 16577781975)) (lf 918820090991247388))) (node (node (node (lf 1597603) (lf 94566456688684) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 137998641790996) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224362949183415074970) (lf 891789696731185164) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473717)) (node (node (lf 1187975) (lf 125352379449398) (lf 1187975) (lf 1187975)) (node (lf 15235375299) (lf 137999715532836) (lf 15235375299) (lf 15235375299)) (node (lf 130307766132933) (lf 882786895388868628) (lf 130307766132933) (lf 130307766132933)) (lf 3457387)) (node (node (lf 50029725442067) (lf 8634103159368411021388) (lf 50029725442067) (lf 50029725442067)) (node (lf 1679437) (lf 1130522267282505802) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1044953867785797664) (lf 69826438324303) (lf 69826438324303)) (lf 1026932871938015243)) (node (node (lf 15235080355) (lf 1130480481410842632) (lf 15235080355) (lf 15235080355)) (node (lf 121510599237829) (lf 738665108900970504) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040505) (lf 999917870841004080) (lf 1040505) (lf 1040505)) (lf 981870486714122268))) (node (node (node (lf 11074117765) (lf 112158642372660) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 1130496975025029142) (lf 16040452267) (lf 16040452267)) (node (lf 69825498701911) (lf 7453250294686092181516) (lf 69825498701911) (lf 69825498701911)) (lf 3260743)) (node (node (lf 2214731789) (lf 1008908579568877626) (lf 2214731789) (lf 2214731789)) (node (lf 954875284410613892) (lf 1103489671985922086) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 7969687076654419230742) (lf 128108608413863) (lf 128108608413863)) (lf 3473785)) (node (node (lf 8043618172539877081226) (lf 8634085149367948017748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8707854107422429315212) (lf 7231754255613330292744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811059) (lf 1044925280483147812) (lf 811059) (lf 811059)) (lf 1026943869403299936)) (node (node (lf 125355869642884) (lf 1103489669972656136) (lf 125355869642884) (lf 125355869642884)) (node (lf 122610110881991) (lf 765686706665242632) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244301) (lf 8781650087062056714310) (lf 3244301) (lf 3244301)) (lf 1026906485001322524))) (node (node (node (lf 9740205138888510980100) (lf 126451891093556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 1130496975293464602) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843297) (lf 5682272796012252938260) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 10403111059) (lf 1008923970718318664) (lf 10403111059) (lf 10403111059)) (node (lf 963883583311200390) (lf 1130514568553513002) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121032805) (lf 8191246163922941165590) (lf 8121032805) (lf 8121032805)) (lf 85770967646236)) (node (node (lf 120956816359564) (lf 1026938370838528086) (lf 120956816359564) (lf 120956816359564)) (node (lf 16040714439) (lf 8191020976244990836744) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7305793449980110340134) (lf 1859763) (lf 1859763)) (lf 126453166309478)) (node (node (lf 7046832167) (lf 1103464381473275916) (lf 7046832167) (lf 7046832167)) (node (lf 48934106603593) (lf 7969885227341442498568) (lf 48934106603593) (lf 48934106603593)) (lf 3162395) (lf 94566456148012)))) (node (node (node (node (lf 1138821) (lf 981879284820557868) (lf 1138821) (lf 1138821)) (node (lf 8633859947400709554314) (lf 1103509461450686476) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1558297154224275482) (lf 8559955859918876213260) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326251)) (node (node (lf 112711552966797) (lf 116556688949302) (lf 112711552966797) (lf 112711552966797)) (node (lf 4765294659) (lf 138002265882656) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 738671705970737172) (lf 15772442819) (lf 15772442819)) (lf 3391845)) (node (node (lf 14429642899) (lf 8265096220299510841420) (lf 14429642899) (lf 14429642899)) (node (lf 99739700883462732043010058) (lf 1103500669115629636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 8560262112390119358490) (lf 15906726093) (lf 15906726093)) (lf 102263910498362)) (node (node (lf 1297089471455658000) (lf 1053965466563592288) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 14698569923) (lf 8191047997842755108872) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264484952) (lf 8560262121186212380714) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1035913683047710748))) (node (node (node (lf 1409359877) (lf 8456159284) (lf 1409359877) (lf 1409359877)) (node (lf 129753983303820) (lf 1130522263658627092) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832853197) (lf 7231862344203410636812) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 1302667) (lf 128650914381878) (lf 1302667) (lf 1302667)) (node (lf 46734412161093) (lf 1103492970386636836) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 7305793440084505690132) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309935)) (node (node (lf 85232590831888008332066826) (lf 1035940072937799756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1495237412451287052) (lf 1103509466550960216) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 7453232293481722200100) (lf 16040943823) (lf 16040943823)) (lf 963886877550231636)) (node (node (lf 1351717) (lf 1130485978969063432) (lf 1351717) (lf 1351717)) (node (lf 9003002018649834406084) (lf 7969732104954111623176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139)) (lf 85769960620060))) (node (node (node (lf 13221798021) (lf 1035944469373550644) (lf 13221798021) (lf 13221798021)) (node (lf 3288702993) (lf 1103490770423824406) (lf 3288702993) (lf 3288702993)) (node (lf 123710025195735) (lf 882782497342357516) (lf 123710025195735) (lf 123710025195735)) (lf 3162443)) (node (node (lf 3288604689) (lf 1053944575842664506) (lf 3288604689) (lf 3288604689)) (node (lf 1026937276964839556) (lf 1103492970520854566) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8781695141208057757862) (lf 1044917583901622294) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3219847)) (node (node (lf 15944730714125) (lf 1026937271729553492) (lf 15944730714125) (lf 15944730714125)) (node (lf 7449731147) (lf 8559919828922833928200) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 8191237164420267802660) (lf 2056437) (lf 2056437)) (lf 123154631426144)) (node (node (lf 6912663591) (lf 1103492968507588616) (lf 6912663591) (lf 6912663591)) (node (lf 135804653068487) (lf 882780298319101960) (lf 135804653068487) (lf 135804653068487)) (lf 3244303) (lf 1053928082765594652))) (node (node (node (lf 221195) (lf 8456699956) (lf 221195) (lf 221195)) (node (lf 1396180759362289702) (lf 1103490770692259866) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510288929) (lf 8191029990041315360788) (lf 6510288929) (lf 6510288929)) (lf 3490133)) (node (node (lf 1220629) (lf 117656200593480) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 134703328297008) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638249700) (lf 882790193923620890) (lf 15638249700) (lf 15638249700)) (lf 94561490010123)) (node (node (lf 6375612447) (lf 117656200872022) (lf 6375612447) (lf 6375612447)) (node (lf 1843407) (lf 675614713043927048) (lf 1843407) (lf 1843407)) (node (lf 2007253) (lf 8781532975879558823974) (lf 2007253) (lf 2007253)) (lf 128650914381835)) (node (node (lf 7046733833) (lf 137998104789004) (lf 7046733833) (lf 7046733833)) (node (lf 66526426882121) (lf 7969903241739952013320) (lf 66526426882121) (lf 66526426882121)) (lf 3375389) (lf 954857684640268332)))) (node (node (node (node (lf 1204359) (lf 1008900882584829996) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 134700106776596) (lf 1417261) (lf 1417261)) (node (lf 122610379350171) (lf 6051225687487578062860) (lf 122610379350171) (lf 122610379350171)) (lf 3506477)) (node (node (lf 7527046286980976582794) (lf 117656200593462) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6644359235) (lf 138004279394336) (lf 6644359235) (lf 6644359235)) (node (lf 57731139018789) (lf 747678905225494548) (lf 57731139018789) (lf 57731139018789)) (lf 3539301)) (node (node (lf 1237129) (lf 963882478899740748) (lf 1237129) (lf 1237129)) (node (lf 120410282221763) (lf 1130534361507938372) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941677) (lf 891802890870751264) (lf 1941677) (lf 1941677)) (lf 125353386082376)) (node (node (lf 3422871587) (lf 1053967665184194660) (lf 3422871587) (lf 3422871587)) (node (lf 48933972254741) (lf 74770012176392) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056429) (lf 972885277557686320) (lf 2056429) (lf 2056429)) (lf 918820090991263772))) (node (node (node (lf 4630618117) (lf 116553870278708) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 1130534358286712852) (lf 3288719403) (lf 3288719403)) (node (lf 15101304989) (lf 8560027917512914272268) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 1433735) (lf 102263037689914) (lf 1433735) (lf 1433735)) (node (lf 117111747289283) (lf 1130525563267301412) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 7969885233938512265236) (lf 61029942616135) (lf 61029942616135)) (lf 3424627)) (node (node (lf 120407060603027) (lf 8265105231896812109908) (lf 120407060603027) (lf 120407060603027)) (node (lf 13758980237) (lf 1130534363252768862) (lf 13758980237) (lf 13758980237)) (node (lf 1076488969238724782) (lf 7305676355290286866468) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 116556286296075)) (node (node (lf 55528894341157) (lf 137997836353544) (lf 55528894341157) (lf 55528894341157)) (node (lf 9003002018649834291348) (lf 747672308155727880) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260675) (lf 8781623064364780814404) (lf 3260675) (lf 3260675)) (lf 954848890963263516))) (node (node (node (lf 319495) (lf 117655797940276) (lf 319495) (lf 319495)) (node (lf 3959857203) (lf 1130525562327777302) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162911) (lf 1044912086343614476) (lf 123710025162911) (lf 123710025162911)) (lf 3293515)) (node (node (lf 1204243) (lf 112158239719496) (lf 1204243) (lf 1204243)) (node (lf 56630687899719) (lf 1103503965637296166) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 7231871356900223533078) (lf 1908841) (lf 1908841)) (lf 85770966892555)) (node (node (lf 1279039888305586188) (lf 1053958869493825620) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1695947) (lf 666607513789169672) (lf 1695947) (lf 1695947)) (node (lf 2056439) (lf 8560181053094384680996) (lf 2056439) (lf 2056439)) (lf 1053967664244621323)) (node (node (lf 1035923583015338118) (lf 1103503963624030216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061571270) (lf 1044909887320358920) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3178773) (lf 954857684640104492))) (node (node (node (lf 1269899) (lf 112155286896694) (lf 1269899) (lf 1269899)) (node (lf 172627285393450) (lf 1130531060154433562) (lf 172627285393450) (lf 172627285393450)) (node (lf 123709958095064) (lf 693635709696950292) (lf 123709958095064) (lf 123709958095064)) (lf 3227993)) (node (node (lf 10537312403) (lf 1053965465221333064) (lf 10537312403) (lf 10537312403)) (node (lf 48933166964745) (lf 134703730999344) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630363545429098570) (lf 7969732114849716273178) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1026915279751708683)) (node (node (lf 10671579287) (lf 1026940569861783642) (lf 10671579287) (lf 10671579287)) (node (lf 123159128408208) (lf 7305586267904576503816) (lf 123159128408208) (lf 123159128408208)) (node (lf 8121147479) (lf 8560181054193896308774) (lf 8121147479) (lf 8121147479)) (lf 9329164408)) (node (node (lf 1400875) (lf 1130494775330652172) (lf 1400875) (lf 1400875)) (node (lf 66526963769417) (lf 8560289124092278980616) (lf 66526963769417) (lf 66526963769417)) (lf 3522845) (lf 8265060173910305767468))))) (node (node (node (node (node (lf 155653) (lf 954857687056285740) (lf 155653) (lf 155653)) (node (lf 129204361732267) (lf 1103489670241091596) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564384981) (lf 6272559594774731063308) (lf 14564384981) (lf 14564384981)) (lf 3293473)) (node (node (lf 80999653353768227677749252) (lf 8456306742) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824091) (lf 137999849668640) (lf 12550824091) (lf 12550824091)) (node (lf 15504023779) (lf 738671705165398036) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 14295408773) (lf 125352379449416) (lf 14295408773) (lf 14295408773)) (node (lf 57730333745161) (lf 138003608223792) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407411765419) (lf 999883785980215322) (lf 131407411765419) (lf 131407411765419)) (lf 125351036878859)) (node (node (lf 1826975) (lf 1053962168028708954) (lf 1826975) (lf 1826975)) (node (lf 14430150867) (lf 693629111553441800) (lf 14430150867) (lf 14430150867)) (node (lf 7986798679) (lf 8560262118987189125158) (lf 7986798679) (lf 7986798679)) (lf 8412490002516081475612))) (node (node (node (lf 1597579) (lf 1035922480751755308) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458404) (lf 1130494775867523092) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 9224371956933029675210) (lf 738667307118886924) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375413)) (node (node (lf 647215) (lf 1053965465221333046) (lf 647215) (lf 647215)) (node (lf 13624729795) (lf 1103475378200330276) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 8560036929110215540756) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 1777801) (lf 8634085144969901506636) (lf 1777801) (lf 1777801)) (node (lf 8634058124478226456714) (lf 1103512763877933126) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438324327) (lf 107756703318048) (lf 69826438324327) (lf 69826438324327)) (lf 9329164360)) (node (node (lf 15235063971) (lf 126452293894246) (lf 15235063971) (lf 15235063971)) (node (lf 119311307530437) (lf 1044909887320227848) (lf 119311307530437) (lf 119311307530437)) (node (lf 137455329968348) (lf 999907975236206640) (lf 137455329968348) (lf 137455329968348)) (lf 85769960472604))) (node (node (node (lf 11074084997) (lf 8456306740) (lf 11074084997) (lf 11074084997)) (node (lf 7449468967) (lf 1130493676490096662) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 7969741114352389636108) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 7600842271574581133446) (lf 8486484160886587736122) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 125907840311429) (lf 1130496976098770982) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 8560262109091584475156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408249)) (node (node (lf 8043492070650799079562) (lf 981901275053113428) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758931085) (lf 6051162634893771505672) (lf 13758931085) (lf 13758931085)) (node (lf 974931) (lf 891802890870849572) (lf 974931) (lf 974931)) (lf 119855828107354)) (node (node (lf 1026915284114751620) (lf 1130496974085505032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 52232641372183) (lf 8191102041038283653128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 8560262136579375169606) (lf 3326217) (lf 3326217)) (lf 8486511165991677591580))) (node (node (node (lf 1630343) (lf 123153758814260) (lf 1630343) (lf 1630343)) (node (lf 29140480991253) (lf 1103472078994309146) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008928926708908190) (lf 8191264172823892541452) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457357)) (node (node (lf 10403094675) (lf 1053958868151468104) (lf 10403094675) (lf 10403094675)) (node (lf 118211393151171) (lf 134701583302698) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121032807) (lf 999881586956959766) (lf 8121032807) (lf 8121032807)) (lf 963856091224653852)) (node (node (lf 120956816408724) (lf 8412724221582542372950) (lf 120956816408724) (lf 120956816408724)) (node (lf 14966972619) (lf 7305577260705321746440) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 909818389160394790) (lf 2056403) (lf 2056403)) (lf 125353654730852)) (node (node (lf 2617548809) (lf 1130534357481406472) (lf 2617548809) (lf 2617548809)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227927) (lf 94562832269356)))) (node (node (node (node (lf 548883) (lf 963864886713696300) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 1130514566540247052) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794139) (lf 7453151215494289850380) (lf 1794139) (lf 1794139)) (lf 3162411)) (node (node (lf 112711552868493) (lf 1008922871206674486) (lf 112711552868493) (lf 112711552868493)) (node (lf 1532063) (lf 134703328296992) (lf 1532063) (lf 1532063)) (node (lf 15772475619) (lf 972858889278324756) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 10256632915856606773254) (lf 128650914381896) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1663051) (lf 138004682096688) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 7969885237237047148570) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 128652189450294)) (node (node (lf 1297089471455674396) (lf 1035951067651424352) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14698602707) (lf 7305604282303086018568) (lf 14698602707) (lf 14698602707)) (node (lf 16577773782) (lf 7453367404769078444074) (lf 16577773782) (lf 16577773782)) (lf 954848888547082268))) (node (node (node (lf 7158066364012550996100) (lf 126450682740788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 1103489670777962516) (lf 130303739076749) (lf 130303739076749)) (node (lf 9224371956382669815962) (lf 972854491231813644) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506485)) (node (node (lf 1302673) (lf 125352782102582) (lf 1302673) (lf 1302673)) (node (lf 8338874188302428700867) (lf 1103489671851704356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 891794094777827348) (lf 128108474179749) (lf 128108474179749)) (lf 3506539)) (node (node (lf 50031738724379) (lf 1026932873280389196) (lf 50031738724379) (lf 50031738724379)) (node (lf 42336231399437) (lf 1130525565817438282) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 747687701318516772) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1053954470104891403)) (node (node (lf 12013887651) (lf 1103463281693196296) (lf 12013887651) (lf 12013887651)) (node (lf 121510599237781) (lf 7231862342004387381256) (lf 121510599237781) (lf 121510599237781)) (node (lf 1040481) (lf 1044953867785797680) (lf 1040481) (lf 1040481)) (lf 1026906483658915868))) (node (node (node (lf 13221601413) (lf 963886874261880884) (lf 13221601413) (lf 13221601413)) (node (lf 1433767) (lf 134700241125398) (lf 1433767) (lf 1433767)) (node (lf 69825364451415) (lf 7969759128750899150860) (lf 69825364451415) (lf 69825364451415)) (lf 3408201)) (node (node (lf 3288473613) (lf 1026922977675739194) (lf 3288473613) (lf 3288473613)) (node (lf 1026932878448541828) (lf 1130511269750145062) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 8559982887014198624278) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 1286173) (lf 1008922872817385556) (lf 1286173) (lf 1286173)) (node (lf 1695823) (lf 7305541231908302716936) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 7305793448880598712356) (lf 679987) (lf 679987)) (lf 1035951068658057312)) (node (node (lf 1368103) (lf 1130511267736879112) (lf 1368103) (lf 1368103)) (node (lf 135804653084887) (lf 7305676339897124077576) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260685) (lf 8560262138778398425162) (lf 3260685) (lf 3260685)) (lf 1026906485403975708))) (node (node (node (lf 79174032212100) (lf 126452293746740) (lf 79174032212100) (lf 79174032212100)) (node (lf 169328347742228) (lf 134700509560858) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338137) (lf 675621310113693716) (lf 6510338137) (lf 6510338137)) (lf 3391829)) (node (node (lf 14161207443) (lf 1026938369496236104) (lf 14161207443) (lf 14161207443)) (node (lf 1035941177349128326) (lf 1103500667370799146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258185) (lf 8560181045397803286550) (lf 7047258185) (lf 7047258185)) (lf 85769960259595)) (node (node (lf 1302559) (lf 1026938371241181270) (lf 1302559) (lf 1302559)) (node (lf 16040845519) (lf 8559955857719852957704) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 7969876236634862157862) (lf 1728691) (lf 1728691)) (lf 126452293746699)) (node (node (lf 7046750217) (lf 1103466580496564236) (lf 7046750217) (lf 7046750217)) (node (lf 66526426882133) (lf 8191246156226359771144) (lf 66526426882133) (lf 66526426882133)) (lf 3195163) (lf 8633913990591875072044)))) (node (node (node (node (lf 1204357) (lf 981879285223211052) (lf 1204357) (lf 1204357)) (node (lf 8633913991695816810634) (lf 1130531059214909452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1558297154224209946) (lf 8781316788803793485836) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375405)) (node (node (lf 6346382602072256233604) (lf 1008923970718318646) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 5033730115) (lf 134704670638112) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 7231862348601457147924) (lf 15772442787) (lf 15772442787)) (lf 3424613)) (node (node (lf 14429708439) (lf 954875279242330188) (lf 14429708439) (lf 14429708439)) (node (lf 99740291179273090748661770) (lf 1103503967650562116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 747687700647411744) (lf 15906726061) (lf 15906726061)) (lf 112159246352456)) (node (node (lf 1335331) (lf 123153759010912) (lf 1335331) (lf 1335331)) (node (lf 14698569875) (lf 8559982879317617229832) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 8560289142783976652842) (lf 2056427) (lf 2056427)) (lf 85769960456220))) (node (node (node (lf 4630585349) (lf 102262634922036) (lf 4630585349) (lf 4630585349)) (node (lf 1062944631225090188) (lf 1130525562193559572) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832853149) (lf 7305649320498383061004) (lf 14832853149) (lf 14832853149)) (lf 3424567)) (node (node (lf 1433739) (lf 128651317035062) (lf 1433739) (lf 1433739)) (node (lf 55530505183301) (lf 1130514568150859812) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 7969876226739257507860) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 85232590957989897410068490) (lf 1053954471044661324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 182524098150412) (lf 1130531064315183192) (lf 182524098150412) (lf 182524098150412)) (node (lf 16040943791) (lf 7969741127546529169444) (lf 16040943791) (lf 16040943791)) (lf 963886877818667092)) (node (node (lf 3557138469) (lf 1103466580228128776) (lf 3557138469) (lf 3557138469)) (node (lf 9003002018649834406036) (lf 8191093033839028895752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3219847) (lf 8781541999571487998020) (lf 3219847) (lf 3219847)) (lf 85770363273244))) (node (node (node (lf 1105927) (lf 1053958868151468084) (lf 1105927) (lf 1105927)) (node (lf 1369121227842879504) (lf 1130514567211335702) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123710025195727) (lf 891789696731316236) (lf 123710025195727) (lf 123710025195727)) (lf 3195211)) (node (node (lf 9731940489) (lf 102263038083130) (lf 9731940489) (lf 9731940489)) (node (lf 1630279) (lf 1130514568285077542) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 6125057705276382412822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3416479)) (node (node (lf 18143888187405) (lf 1035944470581657684) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375989319) (lf 8781280757807751200776) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 8560172045895129923620) (lf 2007267) (lf 2007267)) (lf 123154363039840)) (node (node (lf 30239724199971) (lf 1130514566271811592) (lf 30239724199971) (lf 30239724199971)) (node (lf 122609976533143) (lf 891787497708060680) (lf 122609976533143) (lf 122609976533143)) (lf 3260687) (lf 1053928083168247836))) (node (node (node (lf 352267) (lf 1008908577555300406) (lf 352267) (lf 352267)) (node (lf 1396180759362289686) (lf 1130514567479771162) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15101321437) (lf 8559964871516177481748) (lf 15101321437) (lf 15101321437)) (lf 3539285)) (node (node (lf 46732801187861) (lf 119854821228616) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259987013) (lf 138001863180336) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 891797393312579610) (lf 1925227) (lf 1925227)) (lf 94561624227851)) (node (node (lf 2080595991) (lf 8412724223781565628506) (lf 2080595991) (lf 2080595991)) (node (lf 1843405) (lf 6051207670890045292552) (lf 1843405) (lf 1843405)) (node (lf 2023543) (lf 7453376409769309945894) (lf 2023543) (lf 2023543)) (lf 128652189565034)) (node (node (lf 7046832137) (lf 1103472078054785036) (lf 7046832137) (lf 7046832137)) (node (lf 53332287332425) (lf 8191327221019652587528) (lf 53332287332425) (lf 53332287332425)) (lf 3440925) (lf 1008900880974020652)))) (node (node (node (node (lf 1335431) (lf 1008900882987483180) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 137998641659924) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733373595) (lf 6125012663782550487052) (lf 121510733373595) (lf 121510733373595)) (lf 3522861)) (node (node (lf 7527046286980775231620) (lf 1053962166686400566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 13356277955) (lf 134706147213344) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 7231871355800711905300) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359079)) (node (node (lf 1777815) (lf 981896877006602316) (lf 1777815) (lf 1777815)) (node (lf 129207314784459) (lf 1130514570432561222) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906676941) (lf 91262686642208) (lf 15906676941) (lf 15906676941)) (lf 128649974579211)) (node (node (lf 6644097059) (lf 1053967665586847844) (lf 6644097059) (lf 6644097059)) (node (lf 1531272257522516036) (lf 882780298318970888) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056413) (lf 999906875724562480) (lf 2056413) (lf 2056413)) (lf 963856087936057372))) (node (node (node (lf 2483200005) (lf 117653516124212) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 1130488178931875862) (lf 3288719399) (lf 3288719399)) (node (lf 14832804045) (lf 6272640659568023879692) (lf 14832804045) (lf 14832804045)) (lf 3440955)) (node (node (lf 1695879) (lf 918836586618650682) (lf 1695879) (lf 1695879)) (node (lf 125907840311491) (lf 1103509463061299236) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 8560181044298291658772) (lf 61029942616103) (lf 61029942616103)) (lf 3506547)) (node (node (lf 120409073885339) (lf 8412679184486756958292) (lf 120409073885339) (lf 120409073885339)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 7453250307880231714852) (lf 1958125) (lf 1958125)) (lf 116557561659476)) (node (node (lf 125905692565667) (lf 1103472077786349576) (lf 125905692565667) (lf 125905692565667)) (node (lf 1761367) (lf 7231871349203642138632) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 8560289157077627813956) (lf 3285391) (lf 3285391)) (lf 954848891365916700))) (node (node (node (lf 581639) (lf 117656200593460) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 1103509462121775126) (lf 3959873587) (lf 3959873587)) (node (lf 122610245099727) (lf 7305793435686459179020) (lf 122610245099727) (lf 122610245099727)) (lf 3342667)) (node (node (lf 1543675923) (lf 112158642372680) (lf 1543675923) (lf 1543675923)) (node (lf 98530627489893313900199942) (lf 1130525563401519142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 7305658333195195957270) (lf 66527500755045) (lf 66527500755045)) (lf 112159246352395)) (node (node (lf 86322065875085) (lf 116556689244244) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695943) (lf 6051198663690790535176) (lf 1695943) (lf 1695943)) (node (lf 2023651) (lf 8781541981979301953572) (lf 2023651) (lf 2023651)) (lf 125352379449351)) (node (node (lf 126455045701766) (lf 1130525561388253192) (lf 126455045701766) (lf 126455045701766)) (node (lf 8191327264458147414166) (lf 7305793433487435923464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195157) (lf 1026915279751774252))) (node (node (node (lf 1400971) (lf 116553870278710) (lf 1400971) (lf 1400971)) (node (lf 172627285393434) (lf 1130534358689366042) (lf 172627285393434) (lf 172627285393434)) (node (lf 1859683) (lf 7231817312605183361044) (lf 1859683) (lf 1859683)) (lf 3277145)) (node (node (lf 14295408787) (lf 123153356161096) (lf 14295408787) (lf 14295408787)) (node (lf 57729259986953) (lf 138002265882672) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630363545429098538) (lf 7305658335394219212826) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1053936877918584843)) (node (node (lf 1302683) (lf 1026940570264436826) (lf 1302683) (lf 1302683)) (node (lf 1728595) (lf 7453160220494521352200) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 8781541983078813581350) (lf 8121147447) (lf 8121147447)) (lf 774704901304713244)) (node (node (lf 58827831877675) (lf 1103475376589717516) (lf 58827831877675) (lf 58827831877675)) (node (lf 12691792317210438565960) (lf 5534689831825006821388) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178785) (lf 918828890037256236))))) (node (node (node (node (node (lf 548871) (lf 954857687458938924) (lf 548871) (lf 548871)) (node (lf 102815948431523) (lf 1103490769752735756) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101272279) (lf 666609713886167052) (lf 15101272279) (lf 15101272279)) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 1008918473160097846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550758555) (lf 138000118136864) (lf 12550758555) (lf 12550758555)) (node (lf 15772459235) (lf 747678904554356756) (lf 15772459235) (lf 15772459235)) (lf 3473755)) (node (node (lf 117108525670533) (lf 125352782102600) (lf 117108525670533) (lf 117108525670533)) (node (lf 12101532535098123534404) (lf 134705744511024) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023324234498250) (lf 7305793443383040573466) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 128649974415371)) (node (node (lf 53328528777233) (lf 119855224127578) (lf 53328528777233) (lf 53328528777233)) (node (lf 14698586323) (lf 6051225685288554807304) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 891806189405732906) (lf 7986798647) (lf 7986798647)) (lf 774704905868115996))) (node (node (node (lf 1335443) (lf 1053936878858616876) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 1103475377126588436) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 9224371956933029675162) (lf 747674506507845644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391797)) (node (node (lf 81605370723245044590002182) (lf 123153356161078) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235342531) (lf 1130496975964553252) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425509) (lf 8781397857995132813332) (lf 128108474425509) (lf 128108474425509)) (lf 3391851)) (node (node (lf 118757323341960) (lf 1008918474770874444) (lf 118757323341960) (lf 118757323341960)) (node (lf 8634058123378647646346) (lf 1130534361642156102) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030076833871) (lf 108856349163552) (lf 61030076833871) (lf 61030076833871)) (lf 954875280248963148)) (node (node (lf 11476983971) (lf 128651317149802) (lf 11476983971) (lf 11476983971)) (node (lf 119311307530389) (lf 6125057697579801018376) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735135) (lf 1071965570347876400) (lf 8523735135) (lf 8523735135)) (lf 85770363125788))) (node (node (node (lf 13221568645) (lf 954875276826345524) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 1103473178237517846) (lf 11745452199) (lf 11745452199)) (node (lf 53332690034775) (lf 8191102043237306908684) (lf 53332690034775) (lf 53332690034775)) (lf 3211591)) (node (node (lf 1187857) (lf 981886981804605498) (lf 1187857) (lf 1187857)) (node (lf 125908377182341) (lf 134701314867238) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777095) (lf 7231817313704694988822) (lf 131407277777095) (lf 131407277777095)) (lf 3424633)) (node (node (lf 8043618172539944263818) (lf 981901275455766612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14832738445) (lf 6124949611188743929864) (lf 14832738445) (lf 14832738445)) (node (lf 974899) (lf 909817289648767012) (lf 974899) (lf 974899)) (lf 119854821228555)) (node (node (lf 125355399856260) (lf 134699301601288) (lf 125355399856260) (lf 125355399856260)) (node (lf 103367511432038939215151174) (lf 8560036922513145774088) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 8781623065464292442182) (lf 3178765) (lf 3178765)) (lf 1008892086491807772))) (node (node (node (lf 1122313) (lf 125352379449396) (lf 1122313) (lf 1122313)) (node (lf 169328347856932) (lf 1130493676758532122) (lf 169328347856932) (lf 169328347856932)) (node (lf 1008928926440472734) (lf 8191327223218675843084) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3490125)) (node (node (lf 12013707411) (lf 116556286296136) (lf 12013707411) (lf 12013707411)) (node (lf 127008023044291) (lf 138000118186026) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047274569) (lf 7453367393773962166294) (lf 7047274569) (lf 7047274569)) (lf 1008892087498440732)) (node (node (lf 120956816408716) (lf 1008923972329013334) (lf 120956816408716) (lf 120956816408716)) (node (lf 16040714443) (lf 7453151213295266594824) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 972868784883105830) (lf 2056371) (lf 2056371)) (lf 126452897874022)) (node (node (lf 7046750245) (lf 1103463281961631756) (lf 7046750245) (lf 7046750245)) (node (lf 1777753) (lf 8781532959386884407304) (lf 1777753) (lf 1777753)) (lf 3277079) (lf 1053936877918666796)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486484153190006341676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167022243) (lf 1103500665357533196) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232909840411) (lf 7969660049559096819724) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 95118293049477) (lf 1035944469373550646) (lf 95118293049477) (lf 95118293049477)) (node (lf 12483674270) (lf 134703462531104) (lf 12483674270) (lf 12483674270)) (node (lf 15504007363) (lf 999880487445200916) (lf 15504007363) (lf 15504007363)) (lf 3514795)) (node (node (lf 10256777031044682629126) (lf 128651317035080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 58829979623499) (lf 1103490773510832196) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941739) (lf 8560181047596826542106) (lf 1941739) (lf 1941739)) (lf 9329115190)) (node (node (lf 10625756950164884652048) (lf 1035951068054077536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14430134467) (lf 7453178234893030866952) (lf 14430134467) (lf 14430134467)) (node (lf 8121147481) (lf 7453376411968333201450) (lf 8121147481) (lf 8121147481)) (lf 963856087936040988))) (node (node (node (lf 1089541) (lf 128649974431796) (lf 1089541) (lf 1089541)) (node (lf 95119165653132) (lf 1103490770289606676) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101305051) (lf 6125057699778824273932) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 1433745) (lf 126451891093558) (lf 1433745) (lf 1433745)) (node (lf 1613893) (lf 1130511269615927332) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 972858889278455828) (lf 130307497435301) (lf 130307497435301)) (lf 3539307)) (node (node (lf 50031738740763) (lf 1026932873683042380) (lf 50031738740763) (lf 50031738740763)) (node (lf 182524098199620) (lf 1130534361910591562) (lf 182524098199620) (lf 182524098199620)) (node (lf 13503584176538449985582) (lf 7231871364596804927524) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 112159515148364)) (node (node (lf 15235113123) (lf 1130484879457419272) (lf 15235113123) (lf 15235113123)) (node (lf 119311307415701) (lf 7305649318299359805448) (lf 119311307415701) (lf 119311307415701)) (node (lf 991329) (lf 7969885260326791331908) (lf 991329) (lf 991329)) (lf 1035913683047874588))) (node (node (node (lf 11074183301) (lf 1008922871206674484) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 137998776008726) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451359) (lf 8191120057635816423436) (lf 69825364451359) (lf 69825364451359)) (lf 3457353)) (node (node (lf 2214731785) (lf 1035930176930496570) (lf 2214731785) (lf 2214731785)) (node (lf 1026937276495052932) (lf 1103490771497566246) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266394310) (lf 882787994900365334) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539321)) (node (node (lf 18143888236565) (lf 1008922873220038740) (lf 18143888236565) (lf 18143888236565)) (node (lf 5302214727) (lf 7453115184498247565320) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 7453367401470543560740) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 123154362990688)) (node (node (lf 3691307043) (lf 1103490769484300296) (lf 3691307043) (lf 3691307043)) (node (lf 122610110881943) (lf 7453250292487068925960) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 8560289160376162697290) (lf 3162383) (lf 3162383)) (lf 1035913684256079900))) (node (node (node (lf 1138699) (lf 128650914381876) (lf 1138699) (lf 1138699)) (node (lf 30239992635415) (lf 137999044444186) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018337) (lf 6124994653782087483412) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 14161240211) (lf 1053959967663112264) (lf 14161240211) (lf 14161240211)) (node (lf 1035945575395639430) (lf 1130525563669954602) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032777) (lf 738675003700281370) (lf 8121032777) (lf 8121032777)) (lf 85771236081692)) (node (node (lf 2214846491) (lf 1035945570093285462) (lf 2214846491) (lf 2214846491)) (node (lf 15101190349) (lf 8781316786604770230280) (lf 15101190349) (lf 15101190349)) (node (lf 9224480056518695862450) (lf 8191237165519779430438) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 128650914381831)) (node (node (lf 3288637449) (lf 1130488178260787212) (lf 3288637449) (lf 3288637449)) (node (lf 53332287348809) (lf 8560181037701221892104) (lf 53332287348809) (lf 53332287348809)) (lf 3244315) (lf 837764096744439852)))) (node (node (node (node (lf 1335429) (lf 8412724198492798189612) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 1130534357749841932) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1558295504352788506) (lf 5682272791614206427148) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440941)) (node (node (lf 7526974222789667537028) (lf 1053959967663112246) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 5033746499) (lf 138003608223776) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 8191093040436098662420) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 963857191810515078) (lf 954875279644983372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 99740291233317385855918090) (lf 1103509465208782916) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941733) (lf 90163174998048) (lf 1941733) (lf 1941733)) (lf 117656804573256)) (node (node (lf 2617548835) (lf 1035953266674679908) (lf 2617548835) (lf 2617548835)) (node (lf 8043744303020015894674) (lf 738665108095631368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056411) (lf 891820483057057840) (lf 2056411) (lf 2056411)) (lf 85770363109404))) (node (node (node (lf 1409392645) (lf 102263037575220) (lf 1409392645) (lf 1409392645)) (node (lf 129753983254668) (lf 1103509461987557396) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101305045) (lf 7453223273088327909388) (lf 15101305045) (lf 15101305045)) (lf 3473719)) (node (node (lf 1695883) (lf 8456699958) (lf 1695883) (lf 1695883)) (node (lf 55531042054213) (lf 1103500666968145956) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041038983332) (lf 8191237155624174780436) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359091)) (node (node (lf 102815008792731) (lf 1053954471447314508) (lf 102815008792731) (lf 102815008792731)) (node (lf 13758980293) (lf 1103512765085892696) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 8191102056431446442020) (lf 16040911055) (lf 16040911055)) (lf 1026937272333533268)) (node (node (lf 6778363941) (lf 1130488177992351752) (lf 6778363941) (lf 6778363941)) (node (lf 9002984002601856041108) (lf 8560027915313891016712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 8560199085085080240196) (lf 3227907) (lf 3227907)) (lf 918820093944234012))) (node (node (node (lf 73735) (lf 116556286296116) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 1103500666028621846) (lf 1466419) (lf 1466419)) (node (lf 123710025195679) (lf 972854491231944716) (lf 123710025195679) (lf 123710025195679)) (lf 3244363)) (node (node (lf 1187981) (lf 1008918473160097864) (lf 1187981) (lf 1187981)) (node (lf 47833655337027) (lf 1103500667102363686) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 738672805482364950) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 1279039888305635348) (lf 1035944470984310868) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7449731143) (lf 5534689829625983565832) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 7969885242734605287460) (lf 2007251) (lf 2007251)) (lf 123153758814219)) (node (node (lf 88859811120685952352403462) (lf 1103500665089097736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 135804653068439) (lf 909801896485978120) (lf 135804653068439) (lf 135804653068439)) (lf 3293455) (lf 85770363666460))) (node (node (node (lf 614411) (lf 102262634922038) (lf 614411) (lf 614411)) (node (lf 11437512780695877238806) (lf 1103500666297057306) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321433) (lf 6051225691885624573972) (lf 15101321433) (lf 15101321433)) (lf 3359063)) (node (node (lf 46732801122309) (lf 119855223881800) (lf 46732801122309) (lf 46732801122309)) (node (lf 40136939708425) (lf 134703462531120) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801067) (lf 972862187813208090) (lf 61030076801067) (lf 61030076801067)) (lf 918828887084204043)) (node (node (lf 6375596059) (lf 1008926171352268890) (lf 6375596059) (lf 6375596059)) (node (lf 1679505) (lf 6124994647185017716744) (lf 1679505) (lf 1679505)) (node (lf 8523817079) (lf 7969885243834116915238) (lf 8523817079) (lf 8523817079)) (lf 9060728952)) (node (node (lf 1333122666856742920) (lf 1130493675819008012) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 66526963769429) (lf 8560262102494514708488) (lf 66526963769429) (lf 66526963769429)) (lf 3473693) (lf 94566053642284)))) (node (node (node (node (lf 1597575) (lf 1026915281094344748) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 1103472078591655956) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 7231817308207136849932) (lf 122610245066955) (lf 122610245066955)) (lf 3178801)) (node (node (lf 253969) (lf 119854821228598) (lf 253969) (lf 253969)) (node (lf 13624713411) (lf 138004682096672) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 7305658332095684329492) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3408231)) (node (node (lf 1220745) (lf 981896877409255500) (lf 1220745) (lf 1220745)) (node (lf 129207314768067) (lf 1103500669249847366) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 882796790993436704) (lf 15906676909) (lf 15906676909)) (lf 9060679752)) (node (node (lf 11208532131) (lf 125352782266468) (lf 11208532131) (lf 11208532131)) (node (lf 1531272257522515988) (lf 891787497707929608) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 1044942872669356080) (lf 2007277) (lf 2007277)) (lf 1008892084880850972))) (node (node (node (lf 4630683653) (lf 123151745351732) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 134700240994326) (lf 7449485359) (lf 7449485359)) (node (lf 14832803997) (lf 747674507178983436) (lf 14832803997) (lf 14832803997)) (lf 3506491)) (node (node (lf 1433759) (lf 918836587021303866) (lf 1433759) (lf 1433759)) (node (lf 125908377182403) (lf 1130531060825522212) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 7969903248337021779988) (lf 57731273252903) (lf 57731273252903)) (lf 3539315)) (node (node (lf 120409073901723) (lf 8634040113371674230868) (lf 120409073901723) (lf 120409073901723)) (node (lf 121509793849485) (lf 5534653800828964536328) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958121) (lf 7969759141945038684196) (lf 1958121) (lf 1958121)) (lf 1008923973335646294)) (node (node (lf 125905692565637) (lf 1130493675550572552) (lf 125905692565637) (lf 125905692565637)) (node (lf 52232775721031) (lf 7305658325498614562824) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 8191264204709729747014) (lf 3318163) (lf 3318163)) (lf 963856090218020892))) (node (node (node (lf 1122439) (lf 119854821228596) (lf 1122439) (lf 1122439)) (node (lf 12550824099) (lf 1130534358420930582) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708973774) (lf 8191237151226128269324) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3375437)) (node (node (lf 1812111379) (lf 963886874261880904) (lf 1812111379) (lf 1812111379)) (node (lf 98531217785703672605851654) (lf 1103509463195516966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 8191102048734865047574) (lf 57731273498697) (lf 57731273498697)) (lf 116557292929035)) (node (node (lf 121506572230797) (lf 8412697199984778100822) (lf 121506572230797) (lf 121506572230797)) (node (lf 1827023) (lf 6124985639985762959368) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 8560262117887677497380) (lf 2023635) (lf 2023635)) (lf 125352379449355)) (node (node (lf 126455515504774) (lf 1103509461182251016) (lf 126455515504774) (lf 126455515504774)) (node (lf 9076798002144061571222) (lf 7453367386077380771848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3227925) (lf 1053936877918650412))) (node (node (node (lf 1663115) (lf 123151745351734) (lf 1663115) (lf 1663115)) (node (lf 172627285327898) (lf 134701180551200) (lf 172627285327898) (lf 172627285327898)) (node (lf 6913040483) (lf 7305604288900155785236) (lf 6913040483) (lf 6913040483)) (lf 3342681)) (node (node (lf 117108525670547) (lf 123153758814280) (lf 117108525670547) (lf 117108525670547)) (node (lf 57730333745221) (lf 134704670638128) (lf 57730333745221) (lf 57730333745221)) (node (lf 1630361895557480490) (lf 8191102050933888303130) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94566053412875)) (node (node (lf 14966579355) (lf 8634112174264247173210) (lf 14966579355) (lf 14966579355)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (node (lf 8523800679) (lf 7969903258232626429990) (lf 8523800679) (lf 8523800679)) (lf 774704901438930972)) (node (node (lf 90068884478223274941366282) (lf 1130496974353940492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12691900407449987498068) (lf 666609712812425228) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3211553) (lf 918828890439909420))))) (node (node (node (node (node (lf 155659) (lf 8043744281021662281772) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 1130512367516958732) (lf 129204227498147) (lf 129204227498147)) (node (lf 15101272277) (lf 7231790286609372577804) (lf 15101272277) (lf 15101272277)) (lf 3457321)) (node (node (lf 95118293082253) (lf 112158239719478) (lf 95118293082253) (lf 95118293082253)) (node (lf 1126002723126591642) (lf 16442064928) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789635) (lf 882786895388737556) (lf 15369789635) (lf 15369789635)) (lf 3490139)) (node (node (lf 954848892909928580) (lf 126451891093576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12101532526851584983048) (lf 138004279394352) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224444023324234498218) (lf 8560172040397571784730) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 8053489675)) (node (node (lf 1297054836638056464) (lf 1026943868396666976) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 972870983906361386) (lf 7986667575) (lf 7986667575)) (lf 774704906270769180))) (node (node (node (lf 1597587) (lf 1053936879261270060) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 134700106907668) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 9224371956933029609626) (lf 882782497342226444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424565)) (node (node (lf 1187979) (lf 123153758814262) (lf 1187979) (lf 1187979)) (node (lf 14161633475) (lf 134701180649508) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7231889370199221420052) (lf 125909316706469) (lf 125909316706469)) (lf 3441003)) (node (node (lf 1269787) (lf 1008918475173527628) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 1103500669518282826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 127550328537120) (lf 61030076833839) (lf 61030076833839)) (lf 1026932874287022156)) (node (node (lf 12013854883) (lf 1103458883646619656) (lf 12013854883) (lf 12013854883)) (node (lf 117112149942421) (lf 6272631650169745866760) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 972888576092618800) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 837755301054070812))) (node (node (node (lf 10000375941) (lf 112158239719476) (lf 10000375941) (lf 10000375941)) (node (lf 1433771) (lf 1130494776001740822) (lf 1433771) (lf 1433771)) (node (lf 69825498701915) (lf 8560036924712169029644) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 1140957193) (lf 1008908579166224442) (lf 1140957193) (lf 1140957193)) (node (lf 1026937276964839618) (lf 137999849750566) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777063) (lf 7305604289999667413014) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 8043618171440365453450) (lf 8412724220483030745172) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15906480269) (lf 630578717843881992) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 972867685371478052) (lf 811091) (lf 811091)) (lf 119856096542810)) (node (node (lf 1026915284114751620) (lf 137997836484616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 103367511405016791359471638) (lf 8781397851398063046664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195149) (lf 8560289158177139441734) (lf 3195149) (lf 3195149)) (lf 1008892086894460956))) (node (node (node (lf 4899086345) (lf 125352782102580) (lf 4899086345) (lf 4899086345)) (node (lf 169328347856916) (lf 1130494776270176282) (lf 169328347856916) (lf 169328347856916)) (node (lf 1004422578034032798) (lf 8560262104693537964044) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3539277)) (node (node (lf 14161191059) (lf 116556688949320) (lf 14161191059) (lf 14161191059)) (node (lf 127008023109831) (lf 1130512369530224682) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 8560172038198548529174) (lf 66527500738633) (lf 66527500738633)) (lf 1026906486007955484)) (node (node (lf 990878240020267148) (lf 1008923972731666518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14966972615) (lf 7969660047360073564168) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 1044926379994775590) (lf 1859795) (lf 1859795)) (lf 126451891093515)) (node (node (lf 3288653833) (lf 1130484879725854732) (lf 3288653833) (lf 3288653833)) (node (lf 53332287348821) (lf 7453376393276635529224) (lf 53332287348821) (lf 53332287348821)) (lf 3293463) (lf 94566053494828)))) (node (node (node (node (lf 1106053) (lf 8634058105779951190060) (lf 1106053) (lf 1106053)) (node (lf 6862972516324592599178) (lf 1103503963892465676) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1558297154224275530) (lf 8191020978444014092300) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 112711552835717) (lf 116556286296118) (lf 112711552835717) (lf 112711552835717)) (node (lf 1597507) (lf 138001997414432) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 6125057704176870785044) (lf 15504007331) (lf 15504007331)) (lf 3375461)) (node (node (lf 84023517546408279781031942) (lf 8456699976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 58829979639883) (lf 1103492972534120516) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726117) (lf 8781559990880253329434) (lf 15906726117) (lf 15906726117)) (lf 102262634921995)) (node (node (lf 1297089471455674384) (lf 1053965466160939104) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14430134419) (lf 7969687068957837836296) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 8781541985277836836906) (lf 8121032793) (lf 8121032793)) (lf 1026906483658752028))) (node (node (node (lf 872488965) (lf 8053506100) (lf 872488965) (lf 872488965)) (node (lf 129753983303844) (lf 1103500665894404116) (lf 129753983303844) (lf 129753983303844)) (node (lf 14832853205) (lf 6272631652368769122316) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 1695889) (lf 126452293746742) (lf 1695889) (lf 1695889)) (node (lf 46734143692867) (lf 1103490771363348516) (lf 46734143692867) (lf 46734143692867)) (node (lf 9003074085041039229124) (lf 1044916484390125588) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3285391)) (node (node (lf 85231410240267290920763402) (lf 1035940072535146572) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 182524098199564) (lf 1103503968992739416) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040943847) (lf 7305658340891777351716) (lf 16040943847) (lf 16040943847)) (lf 112159515197516)) (node (node (lf 8338730055520019054755) (lf 1103464381204840456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 121510330671253) (lf 7453223270889304653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8191246189211708604484) (lf 3187075) (lf 3187075)) (lf 1053928081825792028))) (node (node (node (lf 13221666949) (lf 1026937269984591924) (lf 13221666949) (lf 13221666949)) (node (lf 1958063) (lf 1103489670912180246) (lf 1958063) (lf 1958063)) (node (lf 69825364418639) (lf 8560054939110678544396) (lf 69825364418639) (lf 69825364418639)) (lf 3490121)) (node (node (lf 3288473609) (lf 1053944575440011322) (lf 3288473609) (lf 3288473609)) (node (lf 8412670172895966150788) (lf 1130512369261789222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 891795194289324054) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3187075)) (node (node (lf 18143888236557) (lf 1026937271326900308) (lf 18143888236557) (lf 18143888236557)) (node (lf 6375989323) (lf 8190984947447971807240) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7969876235535350530084) (lf 2023669) (lf 2023669)) (lf 123153356161035)) (node (node (lf 3691372583) (lf 1130512367248523272) (lf 3691372583) (lf 3691372583)) (node (lf 122609976631495) (lf 7969759126551875895304) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 8781695132953935151192) (lf 3211535) (lf 3211535)) (lf 1035913684658733084))) (node (node (node (lf 106507) (lf 128651317035060) (lf 106507) (lf 106507)) (node (lf 65424633159703) (lf 1103489671180615706) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338081) (lf 675621311187435540) (lf 6510338081) (lf 6510338081)) (lf 3473749)) (node (node (lf 7748434236364146507923) (lf 117655797940296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575865442438) (lf 1130534359763107882) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257893) (lf 747682203089240090) (lf 15638257893) (lf 15638257893)) (lf 85771236130844)) (node (node (lf 2214846487) (lf 1053959968602800214) (lf 2214846487) (lf 2214846487)) (node (lf 1695949) (lf 5682272789415183171592) (lf 1695949) (lf 1695949)) (node (lf 2007269) (lf 8560172046994641551398) (lf 2007269) (lf 2007269)) (lf 128651921129578)) (node (node (lf 7046832165) (lf 134699569905676) (lf 7046832165) (lf 7046832165)) (node (lf 66526963769431) (lf 8781541966586139164680) (lf 66526963769431) (lf 66526963769431)) (lf 3277083) (lf 837764097147093036)))) (node (node (node (node (lf 1597573) (lf 8634085127377715462188) (lf 1597573) (lf 1597573)) (node (lf 8633913991695749628042) (lf 1130488178797658132) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122610379350219) (lf 7231799293808627335180) (lf 122610379350219) (lf 122610379350219)) (lf 3457325)) (node (node (lf 7527046280383705464964) (lf 117655797940278) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 5570617411) (lf 134705744511008) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264581) (lf 8560027921910960783380) (lf 57731139264581) (lf 57731139264581)) (lf 3506533)) (node (node (lf 1237141) (lf 963882478497087564) (lf 1237141) (lf 1237141)) (node (lf 120410416455883) (lf 1103512763743715396) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941709) (lf 882795691481792544) (lf 1941709) (lf 1941709)) (lf 123154362794056)) (node (node (lf 2886000675) (lf 1035953267077333092) (lf 2886000675) (lf 2886000675)) (node (lf 1744981) (lf 747672307484590088) (lf 1744981) (lf 1744981)) (node (lf 2056379) (lf 909834881834975280) (lf 2056379) (lf 2056379)) (lf 85766739247132))) (node (node (node (lf 2483134469) (lf 112155286896692) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 1130531059751780372) (lf 1433647) (lf 1433647)) (node (lf 15101305037) (lf 7969732107153134878732) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 1302663) (lf 102262635036730) (lf 1302663) (lf 1302663)) (node (lf 55531042086981) (lf 1103503965503078436) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 8781532965983954173972) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 120407194837147) (lf 112158642733132) (lf 120407194837147) (lf 120407194837147)) (node (lf 14832738507) (lf 1103509466953613406) (lf 14832738507) (lf 14832738507)) (node (lf 16040911023) (lf 8560036937906308562980) (lf 16040911023) (lf 16040911023)) (lf 116557293224020)) (node (node (lf 6778429477) (lf 134699301470216) (lf 6778429477) (lf 6778429477)) (node (lf 9003002017000365523092) (lf 8781388844198808289288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 8560262135479863541828) (lf 3252619) (lf 3252619)) (lf 918820094346887196))) (node (node (node (lf 188423) (lf 116556688949300) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 1103503964563554326) (lf 3691421747) (lf 3691421747)) (node (lf 123710025162959) (lf 999876089398820876) (lf 123710025162959) (lf 123710025162959)) (lf 3260747)) (node (node (lf 1187977) (lf 1035940071326974024) (lf 1187977) (lf 1187977)) (node (lf 47834058006599) (lf 1130522264866586662) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 7231862349700968775702) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 1279038238836817932) (lf 1053958869091172436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7449862223) (lf 5682263782215928414216) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 8191246171619522560036) (lf 2007219) (lf 2007219)) (lf 1035953267681312868)) (node (node (lf 95668720124038) (lf 1130522262853320712) (lf 95668720124038) (lf 95668720124038)) (node (lf 135804116066455) (lf 972852292208689160) (lf 135804116066455) (lf 135804116066455)) (lf 3326223) (lf 918828887084269612))) (node (node (node (lf 1155211) (lf 102263037575222) (lf 1155211) (lf 1155211)) (node (lf 1531963) (lf 1130525562596212762) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 6125012668180596998164) (lf 15101305049) (lf 15101305049)) (lf 3424599)) (node (node (lf 10182981046450943836164) (lf 1026943867054456904) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 57730333745223) (lf 138001997414448) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 7305649328194964455450) (lf 61030076604459) (lf 61030076604459)) (lf 981879286095626284)) (node (node (lf 6375596055) (lf 1008926171754922074) (lf 6375596055) (lf 6375596055)) (node (lf 1843345) (lf 7231799291609604079624) (lf 1843345) (lf 1843345)) (node (lf 8121147495) (lf 8191246172719034187814) (lf 8121147495) (lf 8121147495)) (lf 8456699915)) (node (node (lf 1333122667527831560) (lf 1103473177566429196) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 66526426865737) (lf 8781623031379431981064) (lf 66526426865737) (lf 66526426865737)) (lf 3490077) (lf 94566456295468)))) (node (node (node (node (lf 1204363) (lf 1026915281496997932) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 1130493676355878932) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066907) (lf 7305604284502109274124) (lf 122610245066907) (lf 122610245066907)) (lf 3211569)) (node (node (lf 647185) (lf 119855223881782) (lf 647185) (lf 647185)) (node (lf 14161584323) (lf 1103473179177041956) (lf 14161584323) (lf 14161584323)) (node (lf 13134550210374361710628) (lf 7969741118750436147220) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424615)) (node (node (lf 14563844233) (lf 8412724216084984234060) (lf 14563844233) (lf 14563844233)) (node (lf 8043708269824413548682) (lf 1103503967784779846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906480301) (lf 891803990382395424) (lf 15906480301) (lf 15906480301)) (lf 9329115208)) (node (node (lf 11476967587) (lf 1053968764695822438) (lf 11476967587) (lf 11476967587)) (node (lf 1531270608053633044) (lf 909801896485847048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 909835981346619440) (lf 2007261) (lf 2007261)) (lf 1035913683047727132))) (node (node (node (lf 9463472261) (lf 125351037042740) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 137998775877654) (lf 3154468903) (lf 3154468903)) (node (lf 14832738461) (lf 7231871351402665394188) (lf 14832738461) (lf 14832738461)) (lf 3522875)) (node (node (lf 1695903) (lf 954865384040333370) (lf 1695903) (lf 1695903)) (node (lf 125908377247941) (lf 1130534359360454692) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 8191264177221939052564) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 120409073868947) (lf 963886876543598676) (lf 120409073868947) (lf 120409073868947)) (node (lf 14832738501) (lf 5682227753418909384712) (lf 14832738501) (lf 14832738501)) (node (lf 1941737) (lf 8560054952304818077732) (lf 1941737) (lf 1941737)) (lf 117656804851798)) (node (node (lf 94569074278532) (lf 1103473177297993736) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232775720983) (lf 7453232278088559411208) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 8781560015069509140550) (lf 3227913) (lf 3227913)) (lf 981870488727535644))) (node (node (node (lf 1237127) (lf 119855223881780) (lf 1237127) (lf 1237127)) (node (lf 12550824083) (lf 134700509429786) (lf 12550824083) (lf 12550824083)) (node (lf 8265145767599913156766) (lf 7453376395475658784780) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3391821)) (node (node (lf 1812127763) (lf 1008922871206674504) (lf 1812127763) (lf 1812127763)) (node (lf 98531217821735768226848774) (lf 1130531060959739942) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 882787994900496406) (lf 7047274597) (lf 7047274597)) (lf 117656804573195)) (node (node (lf 121506572181645) (lf 981902374564741206) (lf 121506572181645) (lf 121506572181645)) (node (lf 1958095) (lf 666607514862911496) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 882796790993518630) (lf 2023603) (lf 2023603)) (lf 125353654681700)) (node (node (lf 1035923583015338118) (lf 1130531058946473992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076770979996205891734) (lf 7969876220142187741192) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162391) (lf 94566053478444))) (node (node (node (lf 1155085) (lf 126450682888246) (lf 1155085) (lf 1155085)) (node (lf 1414162721943142426) (lf 137999715434528) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 7969687075554907602964) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 10537312389) (lf 1035953265466703944) (lf 10537312389) (lf 10537312389)) (node (lf 48933166948361) (lf 138003205521456) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355938164155175485482) (lf 891797393312710682) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 94567329103916)) (node (node (lf 1302679) (lf 1035947769116541018) (lf 1302679) (lf 1302679)) (node (lf 6107603027) (lf 8191029983444245594120) (lf 6107603027) (lf 6107603027)) (node (lf 8523800663) (lf 8560199068592405823526) (lf 8523800663) (lf 8523800663)) (lf 7895981168451274506268)) (node (node (lf 96218878664867) (lf 134699570036748) (lf 96218878664867) (lf 96218878664867)) (node (lf 12691900407449987481672) (lf 6051198665889813790732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244321) (lf 8265096202707324796972))))))
set_option maxRecDepth 524288 in
private def p27045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd6406141939cea39ac12580610b36165c2ca8593051a075c05880bf02d6060c0bd8029032606740b28327148616cc5448a6d14022aa45728b0315f6053c206821f0f0116ce02b8a9d13fa282c2d9821b043a27d2505c23d1522282c5398b2b01a2053c1ab8a7a93fb166c0b2859513fa2a945348a8515d22bb4110814f081a1e02521c17f016239ac5218a48800b092c0308e4d00092ace35f85e28c43178c35f85d08bab175412985bd8b7a188252cca5914ee05dc51d4a5982e605d452c4a9d80e201cc5344a958d9e177a53dc0571c910016002877f84960c5603081d6800b166412580770efe08bc37b859b0b2a164c00a80250052202c55f80ab017e05ac0c1809701260c9c0b18329029600140bf8a7a800b009440581930b32092c3bf822f00e6090454e8057000a2a545368b0315f6037c1ab840d09ee0c547388130952b07b410d85b3023a274a2d9c24100e616542c9835109ee203c0fe860d0b66173c05280d114c2103454a40059552299453f8ab91566037c0688004957f092c5924a9d8b32092c3bf822f0b2e0a34521c025101600a42ca8593017e060c0bf8327149a290c51d8a5314b2086c27b840d101d29ee5248a8515ca29a45768ae901a208f403880df000b0d5c20680048eff165c2c98a7a8def16642cb85930dee39e403b877f142a092c1178a7b834a085a50ac77f157e39e47398ae103c6278c02e8a14947300fc6f4477f9cf21bdc1148aef161601cc11c877f02d6060c0bf817b1672297453d8a9d1cb2015c06880a51c9e2b8406881e713c628e45964e4384960a323bfce4302961dfc53d8b0b1c9e2b840f389e31473047454e814d1471390e54e8b2504962b8473d89e300b2030473c86f716160344732822915de08e403985950232061c52e85fb1c8616bc2e685df014a043472c83bb08ce2ce273dcb2504962b840f38b0a9cf339d437b45eb8da217aa73bc5c70b6617f40c34e758b32165c2c98231046a01ec12385ee9ce71bdc2cc85970b26029c05680d50462195e11a85ef833e085a2ddc6d10b9d001609885eb0bde16cc2dd85cf0cae029400283109ce317bc35786569cdf17ec0c44b2d81be015c5964e67830e397e0528e5f0bf5285601f806a8eff165c2ca814580f2051237bcb0b1cd62bbc37b821b157e087450a804900ee1dfc54e8b1913c6399c0a58e530125399e02a80d11cca08e40398b25030605fc0bd8b3914ba29ec72c8e4981be0294596c5cd0b9e17442d785b30b6e17ec2f585e3031204c4222810c964b165c1464b19809201dc2cd80d3037e024c012811d02c6202e0bd8e3e900f17f42edc6d10bb51bde37b8597051a1dfe724824b15c22c2c0f081c1157d1bde37b877f10151bde2ca86f71cce164c2b185590156060c0bf817b1672297453d80df16322cb47038b2507c60f0c4034e6d8dae1ad2405c5950b26158c2ac818302fe05ec59c8a5d14f610345968e07164a0f8c1e1880a9cd7165c2c98e6980f639a272ec3390645390e06c80df1c851dfe2cd85950b26158c2ac80ab016202fc0c1817f02f62ce453d8a9d0896103472e8b2d1c0e0c8c1f1877f06720592352c6d30d4939862cb85951cc139a612382128383070400a81c89ccf2a74732c16b0b2e16540b6816f14f62974731c0791cc1392672b8e489cc303a40a44e5f8d9e173258cca7b153a397472c80710b3616542068781026205940b185ef008e025c2dd83290cae0c441498343163139760a5814d029e28e450a8e5b808e024a72cc5950b260d4c1a78b251c0e2cb272bc597016e02e41464e499ca6395c1258ae11616079c72489e29caf394c72489e31616079c0f68ae11c9a2afa72ac40507b93926724806a9ca7165c728c0ab015a0a32727c061049639360ce81d69c970184125819d03b139262cc85610aa2010c02284b29c5b018c14d8e2c9c8f005c01481be9c8b01146f44e439c7e29ea720c0d300d538fe2cb85951c7b01e40a44e2d8ac6156417582ed06ce0f720d4ce2d0c6d069e0d381a90ad938ee07881249c731b0c71bc6d30c490f162c182d9078938d66fe802a9c6701240e1462f8dae18ba718c10102c538be2b88383080610f408083b29c5b1b5c3114e2b86fe0e72714c2571c4f07441384e2586ee030a35cc6b90a9919b6363866c8cff19fc36b85f09c470dc42334e21882209ec70fc6870d1a18f270ec6691c371b5c33f46758dae19d2313c6c70c4d38661c08410811310fc0444e17835a092410840898112059270ac5610aa6376a709c247041d384612282109c1f0fa41be839a9c1b004c01382c89c1706840cf82869c130a1c03d819f048e08421f0c2a307c1381e03e836105460c9a143c597050d381603182eb0b120ba2701c6491c031abc2f24dff816a02ec0154dfd8342068c2b64dfb80c60d841744df980fa164c4ed8363064d37de1b580c29beb156c2b383dc9be7164c2cb88d09be3017403543e180fa0d8418f43db87c215741ed4def88e6168a6f6c9d3081a276a6f1c07d053a378a6f5c35b08c3018c14d82ea88bb118405f845c9bd3017406b806a9bcf0d742314de580ba0d6c1754de3866a0d6418f4de186b60ba26efc51f1bbb158c2aa8ddb887e168a6ecc1a5041d1a4636986909baf10dc2d14dd5861a105236ac6d70da9374e1c383890055077e0d2824503bd37462228381081d) (q (ReplayFast.packedGroup 6 0x203a44dc049045222560cf81be8b9f173c052482d81be042a3f2c5ad11f91f761c0844508211c2e22289888c4b1b4c31246398da618e2340cab30bfd18de26482ee8c1721b4303c5a910dd14a63598606889b1f744d2427b9cbe06320e1c1c30b26165c7398df28387164c13d81c30362064c41641c38b2e09ec0e1817b051a091c2c98599045e20b43f2825903663a0a0e1c5931ca61c2c4598a6d0386091c125824f14d218cc0cb81e1089a29920e1c5950b26226c45985590b2e158c0e1828d030629dc2258447112a3954451427b84f626842cb8e530c6e0a340598237048e092c1278633039a113430e880b004a004c0df82190a522a240f389fd137114a631980590dee27f43058e7b03ce270c4d8816f0a51182e5778ae115ca2ae44e381fd019a182a226c6f70b3629845368a6901a2079c4da844d008614a408e8219043a058c04989ec8c6f26840bd817f030629dc2d489f88c6716dc56345518da61a0213dc9a10b02096c2a885610b32164c2d48a1704f618dc31d86d70d8e188c319826504e206dc0e889991426267a50bc9a10b52164c43649a184b615442b085990b2626942bd886f04f618dc31d86d70d8e188c319826504e206c40db81d113362684509c4ef096127e62c989a50b2a26042ac85630886112c223896f1caa263a362c6c70d8919ae369866a93e3096413349e784b209ea407c25904c91fae0bd828c8fbb16b44c8461d82f2290a307c25b04f513d66f689b483af0d7c06141c9847208ec56141c38b2e05fc14640c581c6202a050c0a10b6e093c2cd8593164a02fc0bd817f030614e4062816301fe04742db824f0b262c9405f8539038607240f689df098e27020e4c24f0b262c9405f853903ae2a8456f84ef0391075e1278593164a02fc29c80b7098e075c0ce8abc838707bc0f989c1137a06740df40c5825a02ac05880c5023a070c27a860f029e2a0c4dc84c703e62a62307ca67136a131c0f98a7889eb27e44d484c703e6284a0e1c0ab0162396a062c59b0aa215642b180c50126397404c804b024a0edc1b9840907c6132c5418a67029a288a062c0c50386279c0a689ec8387054c0a78a16818b286c530815113e102862cd80a1049e031408e8b2502f6058c09685950b2e078427a88110fda070c3ef44f58b2a165c0f085a90fde204c3f081c38256064a096c7870b521e12062c0a103ce07a429e89de81430314050844d02d638fc01380790b2a290c09686f71cd6164c27a84f703860d6419341c3952205bc529412d818a16542c98597101e1fac0f0812d0385113608c86f28387165c2c987eb0fba064e12c8e8281430314050816b0476016473585950b26165c0c9880f0fd6209c0f381e9153a04b422689c313be26d40cb8e3f03fa0094009802701b2038c30781c31bf226b435f84ab13a616d44e58293007a00320c9c0c502d61bdc735859709ea187437980790326030414646f39cf228ec0b68a3e8c3b03140b58a4315da05b451944f582d62a140b6816f14d2290c524419389ee079c0b585950b2626c44e98173064e26d40138e3e818b187437981e1018a187437b85af0476016473584f51492064c08585e50d5e174c052835106aa2b9a27ac1e1018a13d437b81970a5103160628e7b01a227f453f461d89ea1bdc7298e6b03c2079c0e68ae90a52270c4fe8aa48c1b07f4305c0a50b761832294c073047601642ea82530a5218740fe86cf0c152ba60658e7b01a227c458c8a7e89eb1bdc0e585610ab2164c2cb87ef104e07840f487e903a2096c41187e1099e099431686230c861b5c34c863704f213d424e84ef103d2b9e2ca859315d2381c5734a9d83c2079c4de45af8b2e05fc14680c1048e16bc08c8e7a8b5f290c54e85ae9c8317fc2dfc6bf0b7d16be52185af02322bb60f389b4946305340c345af8232045c08d8aed0b5e17ec5188a3383ce26e2518c595030e063c0a684691462118c2368a3295db016411e85cd014a0d441aa81e70b2a164c4e98e07139d16de37b823d000a3a147208aed0b6e05fc5218a67150605b408c81171382288c02a814d1ccd16de0028aed1c82291c2db816f15052bb62cb859300da01c40398a67158605ec5764e4181a22a0a2dbc005148e015c37b8e85047a02942e685d10b5e16dc2fd85e31c822b0c5418e7f00ae16542c9810d0776063c234845d15b60f0c2228449159e260c70384f715a539062cb859300f6091c10982171cea005400d819f154207b472089c09d0b16542c9835106aa2b4c7038ace821f015c0528621021d39fe06c80df1cfd3a0e13281a904f53a0636b86369cff202c5334e7d817e0a32503c5950b2601f470383230672281a73dc0d1019e26e273cc16f02e62982312c62504c92c6e56984bf1635171e36885c69ce716a44674e718b522602736c54d1cda1a3a732c6d10c192afe1b38abe9cc305b40a780a5010a173436785c49cbb01dc01f8092965b0d645964e598b6e39262e880a496731afc3234b2d80ee16542c98e5c96570a541e182e0957f165455f4aef8b2e164c038807314da2b94576ce3f048e009410b4ae182da05bc5368e6114992afe1e98466957316542c9835106aa29ce57d8e0715ed290e03c8e608327036406f880b14d1001637b80050325282e0218de893fb010c6f845d58baa02924fac1770f03015c08545b380fa) (ReplayFast.packedGroup 6 0x1b1c34f46778d8e19da33cc6c70d25197e369865e8b6b1afc2da46518d7e19e22eec6bf0bb9173636785cc8c871b3c328463f8c8618fa316c6430c59186e321861a8c13190c30445f98c8617e2343c68d0d0d19c634686708ccb1a34332464f8d1a193a2fbc68d0bed1a8e35986a88d431acc35046638d66198a326c6b30c991a5635986948b731b5c2dc469b8dae1a8a33ec6d70d351906320867c8d171a2c358467b8d5e19ea300c6af0c0116c636885b08a9b1af42a646b58d7615322dcc6b50a9900362dc800c8b6b16d400645b18b6200322f2c35b0bc9285603d8e16940f01ec7084a0180f6384a4f1c0631bc10c7e03e831e813701dc04d409780ee025a258c56f09610c8603e8320864b01f419245078b26141a0edc06103b5076603081d883bb01840ee421780f6085a107c07b041d084603d821093bf01ec6ec421580f608521d9c571076510962ca84248a17164c28544278b2a109a214c5950851108e2ca842285d7018c175411580be045204ac0770129024e03b8092813301dc04c44af8ade12ba25ac56f096912ce2b784b2877315c41dc43b58ae20ed21d8c57107610ede2b883b68a13164c28445058b2614120a1c0790285050603c8140828f01e40a3442b8b2a10aa176c06305d90bbe03182ee85d3018c17449db854637ea0efc06103bd275e00089e293a700044ed49cf8002275a4e5c00113a5271e00089ce938700044e549c18002271a4dec001138526e600089c0936b00044de49b1800226e24d6c001136126a600089ac92fb00044d448c3800226d2416c00113bd075e12781d6901b121c15546f7843206fa248c49100551bce28885a28d6f18a430bc6b30c2d196e28d85a28caf1a040c3465388c611941c584288c8f190432d45e98d9e17a231bc06f0196088401b80828217036c085462181c600aa2f1c8870ba716a44444327849214e2109c07b0b32164c2cb8657042505262028478814b174c052406b8036005403540c786ba030a000c001018e052450b80048293031c03e80010b2a164c2cb86210292009c19380c11465031e00085971c86031c0e18a33048e093c2f186f7149213dc51f4621818e29b40f38a668bc72bec57284f71615031e0638a23000a178a2f2c0610c6d031e06380010b2a164c5118b0b0c422bdc2f2835b0c8e2b9427b8e711305191e1238a068c4300145638b0b0b2a15842ac85990b26165c16984bf09ae25f446181e30c4207e427b81fb15f6203459682308c432b941238a1a8bcb16542c98a728bc7079c31945d18b6e1a722d7ca5d14290c8e322828f8da2194a0eac07d0645031e2f280010b2e390c1478595018e000451d846308d2119c1dd81270b2618842908a5d08ea16bc7038abf0de618cc2e881d50d6e037c30285df8bbe1b3c52945d180e2015405285d10d7e178c0f38a4d01be18122d7c5590ac62b3c5478af707be05b42d7462194461bda16fc0a50c420432147c28f14460012147ca3b018e01c402a82df0dee0d541478a5d0c8e1afc2e880a502da2a240f38a8285bf0b4c51d824f0ac215642c9882c851f0d5416985950002119c1dd846300aa2804147829514ca2c6c52382de94cb16542c98a6180fa0c9a500c3550b2a000423383bb08c6015416d82e105f212fc5004a5d847a090c5634a17849a285a529c5fb031d291e17c8475165128ee1ae80c6940311d456b42dd86ba119a063c0c70002165c16e8e4315b50b7606381e71605031e5118005148e031c5118a4714761bdc03e85950b260304193829d051e08dc703817500e2280416e84bf0c6528ee523800106b228ea063cb2d018d291e2068a330496291a50bc07d06ca16542c98a1694032b3c0f38af685bb01541a98e5905b9031e06780c714010b7602a864705ba0bd456581e715e5292657281e71585291e57d8a3f83ce2b4a51dc5950b2601f450bc327003a285a503c5930b2e01ec10b801b140d285e2ca859300fa285c1914a078b32164c2cb807b0426085c061819f140d28ce0008b249453086c0504a238002165c127828c942f0dd40614a0781aa08d2416c5390a7a134a2f2c0cd0bc9175e2eb80a48d6f29741a88a528c0b01540864001800205ec0b580bf017a01542c9860514da05fc0c18005149a2c0c29c8a330d6e037c25b8b0715ee0bec1a983c3021a380c16f46b78b262922302c0010c0a00122e6c5cd014918160008a33000228fc51d45e5819e2a22000c17f0002291c0f38a4c83ab16542c9835106aa288a000c00103aa079c54445b78da61adc2a641d5950600060008ac70b6e14f40f98ade8003060c066817b02d602fc05880550b2a164c0ea85e50bfe180435f86af0b6a178c2e9800103ce073c0e68a6d160601c406f80a5001a0d3c1478a16800303340b580bf00aa0004001802f021a079c0e78b03014a0f0c1a78a0715f517960b580cd030e063c0c1817b03ce29b4581814d08da28a40908afe83ab05ec0f38a6d02d6079c066805500e220b42f286af0ba618140f1816b017e02f42c98a1b032e08fc05281d5157212dc29c8b0a9493132c29c4a438bf6061a51fc0bd016e393251dc1ed03e62af2519c0bf017a164c263853894472a447038a8e8bdb2acc2f645bb801a02942dd85b09437164c2cb8aa915ca17be03d85ee942f0c9c57d4a13838a27e60cf823093db16a43d949a19c72))) (q (q (ReplayFast.packedGroup 6 0x50a518c37f073619a470d8a3108213dee2d687649ef302ec05b805d0b2a118c4e94b8396822d6459d814f16ad2d067bc8b4102a22e0a7bcc153029a2cfa7bbc5ad0dd13dd60dc84a29ee712a41654f71810a17762ee80f69edf145c28683209edb14542574f6b817602dc2324f698a3a168a7b3c06300c201745de87179a5e07b46b047158e2e0f9c1f987148e2f1c5c1f4873c9ecb288c1324f6383c2078c5eb4f619e1a3a9a7afc06300ba2fdc25f8be89ebb095c0db847d1d4e16147364f5b817602a428b83789eb307845ec4f57972e07a45cc4f5583d607cc68d4f538866168a7a8ccaf16be07ac64c4f4f9dc227c27a6c06300c23d2e24184d29e9302ec00e83371e8f106c18f4f459bfe0baa7a1c36905d53d0669381e71a413cfe05780ad0a713cf614e831e9e7708f40658e48883f107c71e4659834e0c52295c3130a561a2c32c4f39871a0aa42b64ae788620c5c5734a4982e6037c0a68a489e6f0b1402684b29e6b059457980e31c793cce35186849e631a6c31144978c4618b42dc86cd092e1642797c05f00ba0492796c5970b453cae1c382ca9e530ad4793c47f0935150e2a185451dc93c9615984e709353c8e2d08f2182ca058c78fc047012d3c7618d83489e370cb478cc6650d2d3a2625884af00a23a2278bc447081d3c5634d84f89e27147c04882309e23012c04d4f0f88fe1274786ce870d313c2e2b885a29e1306d42514f0780420c52782c2b71e071ad4780c67107353bfe33886b49dfb14bc2a046818d02063a77dc49d1df31a543144edb80ee01ec76d4ef784ae099a77ac4350802397a779cc83029e2ffa778c1b51ddf11fc24e4eed861a103a775c07d00f210bc76f4ee988fe07ec773c30d09f93b961ce8ee384ce3b8631686729dbf0e142144edd8ea216ac3bc4edb8a3208c276cc1b51d4d3b5e2d486ee9dab111c2084ed3871610a2768c6b904e53b3e03b807908720592766c0b101660a32615c15118553b2e02580969d933a0413c41ab835606b42b64ec786a20a5425f82e09d8b037c16f4ec380ea0d3c2e64ec182f60a140a04ebf833e083a75ec05f1d79390e1c58e428e4f11fc25047199d6a030c03c82868e271c6438982b50e4d1c6615b82b10e31190633686a68b8719042e14ebd80c60f6a652c23b047a329275dc40d06213ae627b83129d6f05cc06f812e8a5b13dc2964eb580f6091c0614eb38a22141a16fc05705bd17b60b9812f0bda0432045c51f011608c2758c4b30a36147404d406b818202bc03581d89d5f05e407481149d5b0d9c1774e9786c23a5a755c285140117d604083330bea055a754c43f012205a2753c47d09393a9633e868e9d4710e423c4ea1886a168a74fc43507613a761c584248ed7038c0a047678ed61d9a74dc38507613a6628685a29d2f0a8c1754e958a2a168a749c6790d4d3a462ca85a29d1f01bc03981b504490b467268330858f0b1c00b82d09d1b035404b4e8b80960cec744c29d05913a1e31682649d0b114423c4e838cc60cba73fc663066139e62178385076539de33586910936151c1cd4e73870a0eda738c2bf076d39be1c183b49ccf19b41cd4e618ace12c42578051053e0b2272fc3830765184e34d86129cbb0afc2594e5b835227c272cc4850a0939562198e429c9b1a6c32e4e4382761092712c489090e00aa70bc3850845384e08083b29c2317dc703c0f302ad380e30d82249bf708242834df98242058a6fbc25904fd37ce0cf82109bdb01d40398dd88ed716a43b54de186ba38926ecc47f09f936661bf84148fd7091c14287ea9b2b0cbc2fac6630be92cae03a83510b992ca600981be963710fc04480c300ee059258cc43108512c2e14d82e88ba317442614b0780960252581c04d03892bfe0a9808295f715bc0e24af789161412579c43902d12bbe5768da105fe3652576c2f505f23662574c03f01292b9e22d838b08452b960228df095c30e2c2168451084529de14d83d314ed29fe2878a7e95bf05040a280ed08451246249849095b710f42d14ad785420b22569c35b05d52b3e3498683081d2b2e1bf840e958f0cb4561c6650c552afe02f817f01852af6288850a952b2a547374ab9802237c2554c485095d2a96060837895430a2c0614a999cee020a541c18315052a4629880c2951f014416441d782fe017c0eb4a89831202142e385fc8def1bdc0414a858cc60cb2541c24f1bed29e61b38a7894ff121428545dd8bba172253dc50d0a1529e61e982ee94ef0d9c17446bd8b7e177455986bd00d129ce12c827894db0b2c01481c494d30d6c1bc4a678a7e168a52ec0d502be0d1404a4a5380520b2a340c6810219293670581be949304342f68130948f10ec2d14a3f81560a3251dcdfd038d28ce1b48460944716e43114a1b89560b3250bc3450b451b5e0b68e768da7035404946d185360b2a367c0d50686025a363c29b05991afe28982308d7b03dc1f4810c85430a8414f856c845708ac2d146bb84ca09c435cc62f0c451ace1bf82b107351ac60ba8a7a8d5f032473046a9869e2caa085c16f021518160b7860489eb000427a469f809a06fa319c0050c6501a602a8068825f01c409741fd80e607f2098c071026104ce0388132810701bc041431380ea0c4a16dc05b05b50b8602d82e0821b015c086431180ea0c42042c06f01091a4e36386b88d1b) (ReplayFast.packedGroup 6 0x6400783bd086e10e421a82c908da041c26a446d8032003c083806300ba11b45b182ff196111b617c82f116c10ef6087819b08863af405d80a906f20cfc21d846d077a1356031805d16ce32e417a8cb288db043c05d80a91ef20de21dec7150e6e1cc2087c10f03361cf42218ebd00c601841de8da108da110c75e83bd00020bd426a8f8d0bae079c030801b1f4e35aa2ebc06300c2006c7d38aee88db110c75e83bd00c211b417d8c8c88db110c75e8f95077b175c17c806300c2017c1df8ce103ce336a087c19b08863af4652810f08da0ef42eb446d80c6017c02e846c821f110c75e806300c2017c02e8bd717d22df45e0835302ee0f0c08781e917e9043e36f805d00c22f0402f8b7d00c62fa402984d90a7a2fdc5d080d1021e1cfa652c73d033532860318c9580ba271c2d14aed85ee0bf45ed473d888611e22ebc73d07f21cfa236cb79173a0efc236873c85330a646d683031b610a6617f83011b850a5e17a82fb05f236da0cdc2990bae0a5c17c82f500c2066c6b581e715d9066e14c85d7052e0be417d8061033632366c181e71b55066e0cd82990bae0a5c17c8061003632346b28fab03c6351a646c19b0532175c14b82f900c2006c6468fab03da34ca646c1e70bad32060dc8ba784d61d4e77c84a289ab192458842978bae0a640318753052e066c26a8b1d00c235d423980010036078c6aa869f1ed22c0a3a9c5d706060bfc14b819b05321354239800100c61d4c6d88b2114373e142d147538bae0bfc0cd8299174e018c0308a1b00363eac3a94ba780c6018400d8aef1ac23eac5b4c1e31a85286e0f38d688e6f0fc41f487368ea7079c7b344d580c6370417f84d51b5d1cd621b82c88baf0a5c0cd82990bae1cd4031805d14361d4c17b82fd139a2da45ed475394362e9c3a94c718e962eb25d3c7350c922da67c28dee8ea711cc39a875314ce018c02e8a2997da0bc45f14a1b8e6a11cc02e89d500c62fa453385a317ea3e141798bde8ecb003c74687578a32168a3a9c06300ba27544e682f113911d2e0f08bd28e6b02ec05b806300be158c2ac859507be119a392c21d04422e9a389c21f1791192600e800f0ae215bc16645d780c601745f98beb05e22f8426ac479003a003c19f83af05910e8e51489bc86471c4c39282b30e690a66090819a852f0c8c3a685a90ea5066e0cd826f80ba018c5b180611f31066e030819b05f632bc0cd82f504de3e4c02e89a91f1909be0cd82f505f209bc7c9805d1352018402f8053198232846388cb508ee323414c8341066a0a5c6408f7d08460e8c50d81e319290a6600e800f080e0b2214bc0df02de03341948335068632fc607834d029e3dc2137c05d00be09b623a81248337135402e806116ba0c8c136874d03362dac25e84e70e963e243a4419b83361352136c05f00ba1014092419b877601740048b588333066c0cc85b8821f12fc1218e4916720b840058299052e043c137826d0b2216e436044d580ba2da402f812508ea01747b58b68864702ec05b80a900c6018402f805d00a611a426a8f9b1b722d8c5aa8b6916ce0de41948b5902de1924204845f0876102c1c283b7066a0d0c15f8b65167601d41a6829506460c44064853d0c8e2d7c65285d68c9301745b3806116ba2da40318b63003a003c1dd8403079600245b582f3097a2d841668f4d1ef5002602f805d16aa05bc0308b5d00c62d8c029853d16be2db465280d106aa12fc00382e10012002c16f40078c922ce47008e49000e0432191c05d00c22d740318b6316d60c8c25e87570ec936e67cd846909aa36e402e806302422fa26dccf9b09aa02ec054806100ba04845f98bc11b720de417984bd06522f7c19a8bf106463dea6dccdb909aa01745d880611782003c00d8bf50a7a07147af84ef1ef51d5e27084e70ead3de600c800f087610fc0834f598ace156c1ef4dc79eb22f126dcc12109aa36e46e383f907e61cda6e3c06100ba2f040f08bd68d97193c3654db9817602a41bc843b1ef23d6c78544d589aa04842d68f9d05f20bd46e384d500c2006c7d487651f4236e47d3cfa71f5712ac5814db98a7a36e27d4c061003613bc5818fa79f4a078c0f68d649f4b34cc7d1c1e71a8d3e8617c82f51ef202ec0548061097e2b546b583791eb63e7e19f85a29f3b3e547cdc3f90b561dd27cac06300c236866ba81e71b41371e26a8f951b8e0484181806300c207ac6ba4dc7817602dc05480630032371c59083791eb63e6c1fc83f305fe1cdc6d883a7075e040419a846316323cb40a04f9b80c604846e14f9589aa0bd417d82f91f2a04846db4f9585f2135409082fb017602a41bc833f1eb62cc47bc85a289ab3e5426a82fb19770184657cca303ce32ba191c295069a02ec05b84b708ca118c1dd840b06460b8226acf9500c6018464e81eb1975134626a855b09a13e567ca806100c63e6664e8f9783ce32aa7cacf7905ea3e347c9c01d001e15c42b782cd14553e3605d80a906f201847c68f919936079c6544f8f866e3cb27c6c33f14cd286e00e800f14353dc6037802f010a17242e28ab30b9a073c3c04c2982a63dc260fcc1f19e605446144c1f82a6053460f4f8b88623df2738c383087639c27c4c4ef0b123d327c3c31b0a093e1600e800f0a2e3e0e28a82ca86470c8c1884f81852a0c427bfc1731d893df605b80191bb6)) (q (ReplayFast.packedGroup 6 0x54c1a68f708217003417d82f5001200042da82d503ce09b408583c71b3a2bc4533410b83ce0bd42e48c510216078c6a045c98c923d6c39b426d82de033401880db003a003c2348475080e172c2e482c90652066c2ef826d18ad177e06685de8b9305bc06d85c88b9711a40b780cd00020f1c2e4c5df04da366a1e3c649078d0b560b780cd001a0bec17a8009000216d406d806105aa11d420385c90b9609b456c83c71ad9172e23480cd0152003c55985ff0312052c1b980948b9316d423a846902de002406d800d00c2172461f8d6d02a62a5413645c9803a003c1b982c885ab05bc066803107ca036c05d80a900c20de419482d50b760cd43028c471afe1cf4614834d052a17242e285cb1566190c300826d14620c42302c6490002299a2ddc0bb01520de4194806100a635bc61f853d00de1cf46b88d5f0b8a0d5411e85cc85ab02ec0548379000201841a18d6f1592299a0e6c6d901ed042e0a9806f019a00c4029800f0036042c2f085c70ded042e0b780cd0062036c0858605039e073416a82d70b751b661cb84088daf3ddc37246bd881a292233ac153029a30822dac00901e23cba0e9c03500de036c0b7873d019217242e28ab30b6a17340e98780878f3e1405d80a906860de439885a2855f11dc2d1426d82ee0f0c0864199801e006c25581c480330c04586400d80c60064692800d0032018c03081e71a3d006600c816f00be018c0b88ce902da331c006800900ba03c4136805f00c6018466d8a5100ba271c05d80a906f23d6c08781eb19d5043e7c58a668033003400480cd006202ec05b80a900c6006408783791eb60ca40cc83c70cea328421d843f08620cfc0a18c1f0db21b8435e82af0dae172439e81e718a51b5e018806300be014c0f38ce11566036c08581cd0b691af60318c5b1a0a1b5c39e467581e2018c02f856f0b3e19245288b0d140a05a406d815318520ad437343c7817602a47ad837900c60d1465081e715e9066605d80a906f20034031805d138e00240308acd033231041a183451ad2299c1808d788333017c031806119b6036c05d80a906f20ca4066803102a61cf461485c9072e2acc35e86051aea0eec204410f801a00245ac85ff0332043c066803100c601744e3806100be0f1c66d8acd01b61af43268d74878f018c02e89c701e2017c0f183c7024a193623b8b66878f018c007801b15f62aba0ccc00d001200c42fe85c701e2018c030805f00ba014c57987350db204941f28407080a1b8437186e906fa15e427685910d921b043268675060a0f1c15882af01b61cf42d8819918812d66234800d14e303340c74735816e052c00c8063001200340878c1f028610b40a987351f0a316c180853f18c11cd60318a051929043e0a6814b00c601744e380b7015200640078095086e0d0c08781430e6a2c345b347358152003c04a8339086e018c02e89c705fe1cd42aa8b1d08ea108a39ac0a9001e025421b8b66821f018c02e89c714e22d9a006c06300ba271c004805f139a2de406d810f0e6a2fa45ce816f021a2acc2ff800d08ee2db40648b5896db11dc234805d00c6017c5bc816f139a271c0c4815316b32d9c5a5400d80ba018c02f8b790012043c5ce816f01b6043470085e100ba018c5ce80bb01520de47ad800d16b200d401e8b4b06862f6a5acc3290b8e0174031805f16f2036c0308bbd00a61cf45a5834317b60ce45ac8be717960a4c5444b5980c2018c02e8bbd16b231c239ec1530e792d66054800f0452024a006c3290b8e0174031805f16f22e7406d8061177a27344e380f10172014c007801b02963aa421f876516960d0c19c8bdb17ce00f41498a8900ea00345e5819504222eb40e38a6715512a2603981970b611d9601a873d8192021239ac05d00be0f9471d4731803a003c21a87348337054c544410f821e11a402e806300be2de44e689c7001203c405d801d001e2e740b7819b1e5e11dc203837305921d945ed8b4b007a2d941918153019212bc0c484850bfa0c842e38be7065602120cdc00900ba018c08789cd138e03c439f8f2e821f0eec02e8063139a271c05d80a9021e2fa41bc819b081210ec53346df895e09be2b383b68337018c02e8bed00c22ef40f48bd2821f0fb41f8874c8013018c02e819b021e09bc36f8b6d00ba1cc4004805d05e61cf2004c05f00ba04845aa8b59078600225b6c12116c52d9e2d183470ec92d8611d8b6096cb14541914b61847e2f2250dc05f00ba26b44d78b7705e62e0439fc47714cd1cf60908b6a8e6304845b046df821e018c03086df0e62048464e47378002168a398c6df021e018c0908f968e2b08ec35746df821e09bc17a812100c23e42236c46d059109be087801d001e09bc16480bb015211b6203837884df043c090846d04dd1aa60f38c048c8b079c0f68c8e8baf078c648446d886e01744d4846c84df01744d4826f0c920ab40cd805f0bae0f0c5aa82fb1f1a31ca2ebc05d1352066c1378649055a175c17d8f8d1976175e02e832906a602dc030805f00a600645aa8b5d0bae0cfc19a834302ee2d9459d82950dbe2dac25e86a90c8a0a3c188840b081a2d5c0b481428dbf01740308b5d00a614f45b68b5f1d8e2ce479d45d780de01d459d833b16c91356031805f0ace156c1f1446d8c92286a137c10f024209ba1dec6730c5a09aa087c10f003a) (ReplayFast.packedGroup 6 0x1bc03a85190a2a176436e81c118691b7628a85190db91bc61ac81d48ceb07541908385053a0eda2efc5df0dd201bc03985d90a3214540e086dd185d177e2ec85190cea177c19485a10b3a166403a806f00e602a429d8a6706b20cbc190865d05461bc237bc015002e1bd610880c106411bc6268869b0ece120427e46e98bb21ba406a85190bbe14541948097009201d403986f10dba34ea378c329012e012401f80a90dba01d46a28baf03ce34c2374c5d901aa177c1948519012e005c373c35906411b962d086e382761b86212856b050d1b760db81b30df119d62ef807500de01cc33a46db80e201cc6fb46d9815a02bc1088029064119d633a85150eb206e411286190cca0cc4159871a8daf092406146af9a62358c0f68bbe8ceb146437d464d844a0cc430d86668c9306e411246138276074a2efc5150bbe145c39445df8a2e177a302cded037217a670186ac8bbf146403780730dea14340dc872b044a184c6f645d98a1a1c1428a87031bda1aac332807500de145c38083310a321bc403986ad0c36176424c82248bb3146437885150e0614343828ded0d4e19e477845cf89be3b622e5c025002607122e4c4850a1e12c22dac0d5013116c61b584f38306118a22fc04d020d108615b8726883f03cc15b8a2a87c719d46158cf4878f10d41d94347907e238407987aa86272424159893085af254c15b892e81db03b420f428f81a62ba20e9c385084907360be876a833715b4150812f891e00aa06ec29b13c502ee143828c8153069450340618e2e079c5b4405380a61dec0db878280a706cc0da878e801f10e43ab400d841208ba004c5b500be0174007800d033600245b880bb01520de417a805300be0cfc666405385ea073417d805f00ba26b45338cd08013066c007800d0012037401882f5039a04bc0e9805300be01744d68f5b0b45014e19481cd00be01744d6806100a616842188f7d067e0cdc66c8c17198a3394037834d0e2a337a0e9c12f068a0bd40e682fb00be01744d683c714ce339a097c0bb01520de206ec19b017602a41bc8009001e017c02e81d3167a054c01a806f00c22dd44d7819b135a003405c805300360ca439e85c50bd2190c7ad828f067e10c419b8b771efa2dec1488b6f069a0c4c06e816d0d5e04bc2798b6104ee085a147c05d00be26bc4d685a283a7003c0cd800d00ba017c4d789ad017602a41bc83c7068a2ddc53382f31701066e007800d03360bd417d81cd08ee017c02e89ad0b463e1429f8ce6839b017c3248a4e8337017c02e800f135a00344d782af1f0a286a0cac43b076d043e2aa854f07c5042e1bf839a813f00d40cd400f8b6a027c72b800e814710840a1409f821616d400480db001a02ec054806100ba014c1a3810f08be05bc147837906520ce404f8bbb17a22d2411d80d102a61d942e382d6813f02ec054837906720ca40b780db00ba014c148803d05e60654051809f06aa0b5c2e3873d16a214f45a94195817602a41bc833900ba07344d3819516a1073605d80a906f20ca40b7806100ba014c0a980c903a607345e28bb9047a14f45e3432387c61022147c34708be007405d8a6501b611a423a84070b620a4401e828f064615bc5b282ae851f05bc02e832906720a3c04f835303362d3a147c06100ba014c1478bb903a62d1a147c16f01b6018402e80d103362d141478b4e8b6305bc030805d17762f445f0823b01a20f0c1a982de88bf01745cd82f300ba26dc5d181958a7e007405d8a6501520abc1bc833714cd043e00685b502160d1c00480db0172018402e80530036043c5cf8bbf17ba2f540b78291007a034411d82d70bd6171c2d88a89032a2f345d7845f1d56083c5c68277029a3ada22fc21904522bfc5a6431182de034416f42d5837e12ca087c00d1cae16d40858347001202ec054805d021e0b541bc8f5b0692167c21f84311efa2d0436b42d59cae11dc20382d50b460dcc030805d16ca299c5dd8bd103d22f8a16ac05d0b3a15bc4e483490645043e1a680db00c201742e4810f08ea19344ec89b7137e2714147c1770786034411d82de821f02ec054805d06f23d6c1a282d5062205bc22f828f01a227140878bd888bf018402e845f14ce26fc11d89c488bf018402e8bd904762f12188c05d136e043c5d1428f817602a41bc83291eb60a541a680b700ba014c16f82d707760f0c14783110812102c2b8845f021e2fe216ac05d09b20b522e4c5c900c2017423a864d13b226dc4df89c5136605dc1e180d104763b122e4c0bb0152018402e83791eb60d142d18571136e26fc4e289b3081205bc068823b07763b121a3c0bb00ba007403a834714ca272a1a3c5c900ea01742e5834506720d1c4e885a28b9702ec054805d06f21b6c203864d0dba0ac44e445c980e201d4037805d134e2d244be8b3f169a0bcc7a48a6716a10b5e2f082d70b9d16ee2188142839b036c16f85cd077617640e642d785ae0432236c0c915310b562d189dd05e62722136c477033315bc2d1410b8216003417d82f500c209b46908d1d0332344c0f68d1a801f19247c28f9f001d09b6085800d04da079c16a400f817602a400e800f08d90b5617d8d2703c6066468a426d8216003417a81e71a45042e00682fb05ea002401885b501b602ec0548053019a05bc085847706f20ca419f8345066e16ec0f38c511b2e)))) (q (q (ReplayFast.packedGroup 6 0x16a44ac45e98b52245440285e912a10c662d4885685a304f437a8bd903f20c2c1688a4906321f4452487930f6a1f245f1878486332924168813d0dea2f640548b770632181e2d487d2883f1554212431983f20c2c18c841f085a10cc280c5ad0e79107e7968555084a04ec2d487870f6e2f8c3e5431983f2107c21987670f1e0c6426c84db0f2213442c4850109a5107e79685550a9e154c212813b0f1e0c6426c84db09a61e42168c13d0dea2f6437b85df0db207e4185814b020e181c16880f3083e1f5c216874918560adc5fc85ab102e06e4040864c97f3209c5fc80811cfe18a2615c9230b5624d23ebcf2d104a1f5c4994bf9904e2fe44594bbb8c5a09a220fc0f303f20c2c5dd842d0e92376435386ab0c4e199420f87f9982e16ac4428bf90ff1305e3fe888917f306e45fbc25704d11f6e49285ab126d1d2603e830b13ca1f6c2d58749102a020460785a518260a24145836501851f6e3ed881f0102303c2378d9502b12fb64ce85ab130d279648f85ab12591f5e04089e485a321b418587df10ca0b4442346078bbe07e4185860701e62fb42d685a9104e24d43eb899097db03cc0fc85ad0b521f6c6ec86a70cf22eec216881b124e06e42104bbb97763cb23edc81f131224b43ebc42d0102279479646078c0e1f5c2d4884910ce0b4604082b705a237623ebc7db0fae0adc6ec86a70cf213a47934be388fe0adc6ec81b91d2612822f4c1b9010217a46ec46f5804a009c37a4bdd8cca0cc25ecc6f717b200a416ac2a9053a0b525ecc3211bfe06b40cf8bd5859212ca193c049012904f609e8a49064e2f125e8c2710d723bda5e6cef904d12f2634b86990c5a19c45df8268978b08bc1188b9b80922e6a5dfc54b073d2e6e06a8094971b10845c0cf1906610c9e09e832706b20c841538765085a2e6a3b2c7650f1b16ac2d6895a883f0adc1964327840a04f452483270ade2e043c68b8d06b2077c1908027002e0a74083841f134a2e862d5898e971b0c9c2b7878d027a08145c081f914920c2c1ac81df0642009c00b82a9053a041c25981b1083e2e7c5d0826b0c5218ac351867109fa151c240839d13160fcc483441f8b5a16a44538863131a1f1c49388fd01e62e32193c13d14920c9c1ac8321004e005c14e8107083e26644d2886d12661f4415b85ab01e628ac3c6898e883f16b42d48991133621bc49a87d3083e1e32193c327085a1e345ddc55517370a14212458f8936163c1d04327827a29241ac8321004e005c0838b9b173e0c9c5d0c0f308d71f542d587c4864f0c8414e81f9061611ac4c38925132611fc6ec82b70d4e32d42d28cb705020c9c14282a70b2e10942cf88a504ae1604349837d12ca162479c446b8b56267449b8dd9056e1a9c65a866d08d60e825cfc8710b5621825cdc1f9061616b42d488630f8e26240798dd90d4e189c77b88a6971b07441588c9a97032e0401386e69703120c27784b1095e06f414e8dff06412dee24184ef09611e362168f2c8f130e4c09f84248ecf1e243c7878d056e37641be83eb0ecd0c663c4878f056e0c625bcc58909992dde151836106412926219833d8276292218bc0b9062e04f605c84311e5a15bc09e43178b2e08bc118836f067a08ac5308557004e0a1c0bd8142827b10c418b859700fa168c0458555045e08c4212808f027a0a24061801b038906660cc8d9896eb10ec19a835907620e1c1c28a6096e302bc5304b6d8b12135a5b4c44b081d2d3e1ac8a608c4301f41d883b3053a18824aec44912b904e67498726817302e409c8b4e96cf0ad44874b65802e07125acc58907b106a60d48a7289ff12042be84fe96a719c434b4b4986ca09245a44b4f848e085c014836f14c12d360d6819f09612d2610b802914c12d0620283d891f30fd41fb88f8967b159c2ad83d895ff05e4074814294cb1b0c71b866b04ce152c1ce4a5d87de0fe446e4a518056097c1c7c38f0ad919fe1bf8d991c3a0e6a18cc47f14ca126a100c9851346243c4b882d9088a37020ffc98f088e26020ccc67f1c0d04e6100807d06de298400e8375154102e60cc8a51063201f404884311d52059409c8a5d03fe2ba405c4a5d94ba085a574c04d04692a666fb8a898352203a532ce9309f929760cf823494a310c409d8ddf084913fe50d84810a4613fa0ccc199086210942aa84311d2102e610b80b90055292621285551d210b0e1618a31837a12ca50dc6930d4d28562048124940f26242d4898693bf23242d488c68f570fcc1fa8902877b0ef41d0477b90ae16a442a4199850a0ce4218859503321eac3bd49a78492150241fc1a5048a085a3d5c0150026085c05e81408f07038c08343e787e60fd41f388ee8f031eec2d487b88ef708d40cf81c48ecf399c3534765929616a44a647598f8a1cf62d487c68e6f218439ac5a910c51cc62ba857b10611cae1f983f5108114ae1a8852a8e5310e479a409f8192027a38dcf551e810036289800c853301645444297852e0a6238bc4311e3917b606f85ec8e2b00d457f4613885e184a051c17d01451c1601a873c8e0710cc72147018b2a165c0bd81448df7143c72c40ed82fa03b237cc04714b914062808a148dd309144ef46dd8a32143428b85df0dba02bc04c80970dca005c19246dd8a32143428b85df03aa0c8437280170135177e36c86f7012d176628686e90bbe) (q (ReplayFast.packedGroup 6 0x3c4a2c7c12d10a61e442c7444d889a16a45d0458f825a163c429814b0c1603cc32e85a90b5620944cc898f06e6075419285df126519762c7812d10a6182c079814b1336209c4d285ad13220dcc0ea8325126a177e0578027002e0a7415b80810132041c603458f8cba235432e885306e6163c2ef87490b561bd447d86dd17d91d2632e885306e6163c2ef87490de91e4616a8b4e8b1f177c09688530b1e0dcc3c888d58ade3e3a3c8c5ad0b52262440d81b9185e205a2c7c5a901e6052c0ea8325015e00a4013801705aa02640e381070b1e1e4404081b317fd214e0a5812d062e1bc23a4c99d121e1b760dc82b5102d177e2ef8bf90cbb04b437845df825a16a42d68863027b0dcc378412d825a235409e85190a2e177c09687810cba04f4096830b0dba1d2423f88530372240404086e305662392480c5171225214e28c88028e9314544a746dd8cba04b409e85170a2a146418585a9122a254440280810372224436cc25717c6099232ec13d0a32145c2ef812d0a2a1b7418587d9108a214c3c58857109e020423f82c710720acc1988c5d0cba169478a466783f23762096c13d0a2e146418585df025a2b1c28b85a10c161d2433386d9126a16a449946678a2e14542d089290102199c15889008e93146441385a9104904b61858749025a283c4f2813d0a32145c2ef8515187e1f2c2d487c898833b8c1d04c3f941e1d24096813d0b420c2c0408667056230fc2d48515120530fe09e85a10e9204b4507830b0102199c15885151209283e09e85190a2e177c50787b70b521ed2507c749025a04f428b8515141e30fc0dc8817056a3102628c37d0b7131062d4851711b130fe2d4892a941f145c28a892d03722e3440bc0f317921c9a096c13d0a32145c2ef812d141e30fc15b813d0e920c2c62085a901e6146440b4c41827a1d2428c85170a2a163c4144c3f827a146428b8c178ffa16a43fd4a0f827a145428c881f0b5220723a4c13d0a32145c2ef8789061604f428a8a0f182e1d2428b8b66982f219c2d48864941f04f428c86e5941e1f822efc5a10bbe1b925b3c8490b52211a507c5a90fbd20ae12b85850b710b462bb882a827b04f416883730ec91e3e77c826a827b0b44218813d067b15bc796413d85a210c409e833d06e611ae280846a827b0b4409e878f134a16ac1b9898e8f1f16a42d68373132104f609e82d1141e1e3c60b8c3f03720dcc0798b670b56229412b82690c521a5439382b511f52d9e45a825704d218a434a8b670e4d30fe1b986f4985f0ad447e4c1786e62fb23c7c5a90b5a305c61781b901e609ac31486950f1e0dcc47e4c2f86e6206a60bc3731311283e5078bf986e62e7a507c5a90b5a0dcc431478f89ce3ca2371c3311e32128236cc2b70102199a168c2d10dc61b643c086d90f1e23564ac85a912ad1e3e09e878f0db20b445bb813d0616235442a8bf9129e11fc40181b90b2e200c48980810dc6223c3b28257085a168c60b84f90b4a283c55b8c2b8092026a60bc6a70c4e09925fcc6d9061604f45bb82d111aa21543718915100a254404081b912a224541ac83210052005c14e809b038e30c45ecc2b311cd23562cb87650b5210b442b880512a222442d1847f0372095c2bd854f0aa6099431486230d2a1a8c3178271093a13e40e584bb0a42135c4aa46d985a21b8c36c88d5158f1f4c2d487d091ab04f43c7813d05a21b8c36c8789061623543c287b50f9227960dc82b71e36108246ac6e30b521e1c3db87cb0f4a06e412b88a39e1a10823ebc25704c91e263ca85a90f251b8e21986e28db304f43c7813d0db2182c079830b0fae24cc41280810f1216ac4cc81b9056e199c198842d0cc2228c3138bf68f1303cc3c447f986fa0e723ebc0f30b5224d43c4c99b056e2fe236cc13d0f1e1b6237ac8290b562062370c1b116f51b6636c80f305a204f418586e1158e1e242d586f5085a1fe404087d7130d1fe62d589e50ff206e431486950e4e0ad446a46f5827a0b4436c8789158e0c2c37080f30dea02043eb86670562240a37acb77061624ac23f81b91e5a153c2a9888704ae09a431486950d4612743b384f909b21bd44974789958e0c2c09e82d10db203cc3c4841b050e09545ec808104ce2f8e741862897b324b460b81b90c521a545c687268f132b1c185813d0db203cc0a5878917b202043eb8667056224125ecc92d03720d641908029002e0a7408381c719262e3615a88da958f04f416886d906161b843fd80f3103a0adc40bc7e704ae2b1c133466781e60cc433086670cda17e41cf8e0706f6049c21246e181e616b42d4858f0f2202043eb8989085a1b823ebc1b9056e2e32370c0f311561b8477b81271c2218aa3c8c92d08fe06e460b86290d2a13a424e458f8b5203cc40f87fd08fe0adc3f48ef70c5218ac34a86710b1d1b6609e86d90f1f1b9c16ac029002e0b523b3c4810a4613e236cc6d9027a0c2c43288470fbe1d2615b80810662198433c81b508411cd62d687348deb148426646d9827a0c2c2f4847f0b521f844248081056e0cc433086791e4a210a2f4c5a910cd177e2ef813b02c90b4616885e90db229243dc46d98b5229243dd45e985a204f437a8bd903f20c2c2f486d912ae07e4185894f1bb21ab430d880312261bde0dc808104491b66185813d03f21bd45ec82d110aa17a618c85e90c9b) (ReplayFast.packedGroup 6 0xa1c054801a8d3716ac0d6898506630e1410541ad8dc22fb43b281ad1326263c40c886108fe06e4198856b0aae15a412e88a51b421dd4492883d084204ec21984290d1e0c2c5bb869b141e13e42908b80866306b440c88610372263c23f89930eca0cc441e88a50eeb095c2c08f64866320640dc898f08fe1d444c9813b15ce0a1c7048963124a2294054801b0842095c2c0896518a21a3a0d6c7750de9022603f8330803704ec14381ad00520a2c21987030716116c214801b01120c823bac7650eea09542ab865d089a06e46d088a30fb51dd632e85ab037222d46738c5d0cba1d9437082570eea049c09a81c104ca188c55b8e1b196d2ade6d08a7d08de2adc1b784628eeb339c62e85ab0eea11343b286e11c12258c1458289002a00a458d87db064a0b3c6a64b1b86de2c6a673c13b0866258c00a8ce715cf04ec1438963035a02a41458e09197202246d0801b0aaa2b9c1054643856e10845a9810a8b8b190c2e2449984ae16e478184970d82099424c85909b5b095c7b24da18a2e163a6cecee1073d288e51182689b2f39b42104d958372358a6bfc671021535e677c87269aeb2d4c3934d719da209926a6c2b7061a3532494c929084135ae77f839e9ad3095c2c386929ac706dc3f04d5f88fe13ea105c433027639542148183041535560dc8f0e9a6307442614d27822e058a691cd991e6613e21cac0290729348621e813b1dbd20de0dc87d68cff0ad441b4667861a0adc085867f0cde049c3518667050d34764bb85a918b934161ee83df06ce118a67ac25706fe3b92526ca4d1e8a0a6c2594ceb849a1962674c4af00a206fa673ce8d02c9339605f83788cef19dc6e84cdf86c6075266dc2571921336618687668dc31b842198cd18b2e32ca666c36306413296078816299430ac47074a858716323a342ca850d09327628a8b7a9127145425a46e18cba323466686e10b5a3174449837f0b5616b4226890f07e60ac464e8cbf0735224e2d687da8dc333346468ca10dc2229441e8975131e095c492830d11f60ac44c985810a2a33440d7889317f22dec277858900a2398465281be9127262c4498a0e99a31454186839b0cfe19bc09386a3141e2fe45bd805114991b862d4897706fe16a422688a711fa297412b857b07ee042c28a86690ce616e4316848104ca1b844c64ccd99421d92662c37f061a0fcc158839b065a32fe331866e996f32dc6cc8937061a269265dc01500520b2265bc37f1da9297649382b111f922362bd8577111924e64a683f911cd23a645283f31101237e12b857b04e120f64ba837f12951cae395884110c20fcc42a472b907a1cac1fc8838907b20f41fb884c915f222c1fb887c87cf23ec4c9898f12ca262c16c85231b89082e1b18464835f237c1f38a5d115d006e00d81af0416030a46fc8df11d232da46fc93912960fc446f48e987d60fdc4744cb980f200844b14cb791f60fa44b248af927e0fb447244d58aea15ec2bb88ae816f02dc23184d4996b20443ee8808969f097412f802a94372d3c1a448938902286a403c5790af6224a0c4c0f7100e0622659c56f1d2932c615f8caf853a0c82652c56f0b2e0974244856c994315bc2cb843d1d29327649b8c9b861a0cb264ac10102d132460d98264991f134c267836905d132362b7851b0b1d31ce6fe81be96d30e045b44c71855212ba0cdc597005609740cd46778cee1a0a62dc5750af622ca310c047012502e662d80b9085e31c41c2842506e61882638c6130899318628c8f2c92bb111c4ae46138c26316e62d86f098bb25d42d5898498b7235405c4c578896111c4b24b8192c6157c26b824b1201258e1438247042123562b8851708763cb236cc44b12c5184e05c8571061610bc3098f2d0a32145428b86d911aa21943c988470fbe11fc0408b81056621025c0c1b50dc5235605c8613170211ac2b8842f1e5a145428b88d497031b6405c8b810ae210bc79685190a2e145461f84070de92e0605c86d9085e15c479685190a2a145c5c08c57037211fc2b8842f1e5a145c28a830b187e316c04086e30b560acc20388fa98b7101c3ed4b9f8c4e19e41348b9f0941315e21785711e5a145c28a8c3f080e2fb25c0c30b105224dc4ce81b9010211fc37182b3121d1b6605c86130db22e04629c5a90f292e0636c80b9085e15c47968515061617a42d4847f0a2e146442487e10102210c1598b811e491b6605c86d9085e15c479685170a2a184c46a85008db302e421785711e5a145c28a85a90db223562038c3e8db310bc2b88f2d0a2e145428c830b11aa16b4493881b114e02040dc86d8987f10bc1c283b11cf20a74617c04f05952fe628a848309de12ba5d0c5890ad91e3e3c787268c430d641908029003a005c2038620973f0ab407883b6958f3bec1354a0f93261d9c4c5468d8d4e1a3426149e5885e0e1416ac051009a0eda096c51505a902e605c812d027a1d92494cf010d2d02e605c812d0a2e1bc2480c31509ad23564ce87918b5a262236ec37f07e60ad41cd458f8b2e376a05cc12d0b1e02e43c8458f8b1e04b405c813d0b2e11ac32e86f1087e168c1ac8de314c200a400b81c70dba1bd45f681b915560ad4429c90f0e9316ac47d46dd8b5216b44c488fd103606e415a8aaa8cbb1cd45cf40b9825a0d6405c81d48bbf01441664317856e39da05cc3170172))) (q (q (ReplayFast.packedGroup 6 0xa4c4dc81631cf6202c12980d90532187a6a6c16319cf009440542a7854e0c7a66fc0491d1922be20383b890f722bc1fc887a8b4b15ac2b485a4997306040924cb786e63a3265ac24f0a7132961b382ea941f283c4144c8d87ca0f6c0d74c5b890a145437d850b033e281a628c977129a29740854be985e62fa205bcdff016e00aa5c0cccd085121f609b842484031174100487b90f621f41fa88808d633a2c02580770a2a052c2b78091010e08a411582c91c1a150472b89cb137a202c4e0829b00ea075c54188c31cf608e44e389ad13a626c41a686b096ef138c4844b1b90ae042c42f4ae783662a62550c1b3101d283e4d281fb11a5281e2858533041d1fc63f983f50fe124f6242850b112a12c2367c04b0d9d24e63fa881907e6200a494c35d06f123b612681d891d30de41af8540914711244af487393220f56493830d12ed0f2e1e583d5024921be4678523119921b64a683bd10c5204640880e781ce24e2100c20113252156474888e9023243c4ad83f31325039e1fb83f511f9039607280e70ad9201e28985930b4516362ba858c8fbb096412b88728eeb07444c5476f810e05923a6c5130ede32343a6476f8ade10cc796474d84121214289850b0a0e0d9403e831f003a082428986e10e870a2455047198a26164c381c4390b451b860438230899f133c1fb83eb11d9133e47183f112790db62c484ce84ab1d4c13241358b2e006c21c81350ae2168c1b6825506ee3c8c09d8e2f0dc10db612a8597003610e42b885a308f20d040c183b1070a0e0c1b6461399be184a370c01b087211e40c18e2286db0db475146678b1606aa326c821037221a22d2c2ab169d13e61b883770e31126623f84f8892f0c3448b4255880e006a0d6c0090e3904d612a81ad026a193462d85a910de209c45989830372095c1bf849684ab006c21c85970dc2155c2d18da10e0506b600d81350872165c2d4866704aa155c2d18da10e061d0c0d687e9113e20c42d28888835b1d341bf81ad0931199e09a85a900361b843a1876f113e199c1b988888edf006c3a6866706fe06b41b988488e9b204c42f81b904ae02a415a88f48e87215c448880504ae355427388e68c871b0c2c8449986fe11fc4188499109116960dc8642893315ec782449784ca18ac24b8d7e835b11fc24c4135803610e42cb813504aa155c6d085a3035a1c0c3a185a5104a24cc4c081b9056e042c74386728b4b11fc3a6837f08b6169478181b9105216043f3445b856e116a3a6c811123606e44514743908e21b4417885d10e20adc23f837f0b023c0a0d6c01b0872200c4ab891310aa06e423f870312860c3447282b306761b8c07881ac8e0704ec34dc3771e450cc6770810a826b006c65c867506621dbc09a43318e0619d419886670ff6236415a81b50b490cc633a833100361a6c65c8743026b0dc41bb874d026a0a240614703866219d400d869b12ae244c4a1830d11ca0acc19686610cf213ac793469b88a21c0a2d2cd7502150cc633a87750dc20cc44b78933134a26041be82b708960e6c3348e1b0822049c3a64331803610e423f87dd0662199c15b881112be1a6c42e43319236245c4238331089615fc2d288868fbb261433389368dc3006c33a843902761b823bac675127e255c489847f0e9a049c09d894306623754341888f1ad221523a6c01b08721b864b18165002a3a3235ac845056620e234dc37d037224a233ac373003516966b482570d061ad42088671024e32941ce458d8afe160444b436d86da119a22dc2b511b1104e15984eb1e110cc61bf8381127d022621e83b28037006c3708089140d0a0e0cf8e328417152c64840898b5a02220d6c07f02d1022600d86e117d9006e2268089035a0cc400d82550cba16a440d88d50372249c0548167856623f2054cd7904c902260d6843d08fe0cc400d82550ad620643a8874d10c222940dc8b9f0cc21a0c35389930b0223546d68925015225d41c0830d12ca13e450785210b4a0a0c20983b7024e0ab4044816681530cc400d88610ad606b421e881904aa11fc0dc8b9f0d4e1d343a8813b1caa082c214845b061602a427c8a0f0a420a0a0d6c65d035a0cc400d855704aa16a43b2881b1b4206e4451892686630cc4226433b83722f3439343318b5a0cc2141c25f04ba15a4082802b05ca0a0c5c04331835a38bc0d6843d08fe006c12a856b04160cec3f388091022161c1c086930d060cc465a433b8036095423f81ad0ad6082c19d843d03722e7c34185ab18ba25c46e888d5061a1f6a19dc43d105e21642c3885d07021a4c34187dd0663049c71840a9887a0edc0b3833b0ce9006e226801b1c5e16342d480a910361dd40dc858d08fe02a400d8331100e16a44b38d1d114e0e046d6458d803638bc3ba80a9103206e400d833112ea11fc4b283810d362292097c5890ada1234097401b889a06b43ba80a908fe2c6c00d85a90eca34742c6881b06fe06e46d688a680372c6c0d680a9003616a45734b1b88fe06b43ba80a9163616a43b28d1d06fe229c24cc57b09312c6e23f81ad0eea02a400d820b100e0dec2d487650932229a573c94d156f0fac4b347758eea16a455b433180360cc255bc0a910c51dd643080a98b5a06b471785ab015225c443889a5105222d41c0847f03721a6e12b85871ec902a634d8c5d003732e409d8e0912c6) (ReplayFast.packedGroup 6 0x30d46a2821d1a75063628a818c87970f2c6c38c55043e351a1e5c3cb0436088462543cb986e087469e43a393820e8c4da436d86ba1192198c55d15090b8e268836d13b504b60968320854307ec13c429f9e7e150214cc485096224f4062c051095d00f628a84ef1df9007600e8515007a10e4062403d803a00f428a843d0189028673580a1043a26f2062c56f018900f600e85150ade00f406240f98ad20684674403d803a03e401e85150462091c21f815b84020a3207fc0ad154902de0bd8e3c807b03e421f8433016e0a6407f81bf112a00a401e832505922fe40ad82e30b5a23244a6881b10e6264452e81fb1b150a66219843f01f202dc00e816103fe38f4100c0ab19c907fe0128b2881f310fc219859b016e007428a856f03fe3b6c3a681bd037608c40fc8e4f05020a140b0811d01e203e40908201035e20442d481ad0056121c1c6856d0b1216ac14c42018a2a02dc3a6843f086606c410082e3053e23a42a08f3f17f20ab42d6886c853f10fc21984d909de202a100c4330e9a10fc37885a90b56263c4928975061a080214cc861131e229412b829e842b257c24b896e840335f45f881e71b4d07fe00d843f086602dc00e803d112a01341428160816f007428a856f016e03162d18165018a05a20c3c359063d057e1928487053a12ca0adc5ab0b52263c4638819030e218205bc43f0866145400e823516f602dc0ad815f102208040ff826284031cac28a8235086610fc0ad8b7b0df616ac2d48939131e231c0c3c83d124a262c4ba81fb04b208020afc515003a08d4219843f016e056c5bd815f030e07fc14c8214830f145411a8433087e056c5bd86fb030e0a6626c880b05c5098e65a824f1cf9085628a8b7b1e7e10fc47441ff8a2a1214503818d802a00a45ea41878a2a15020afc515003a08d4219843f016e16ac2d485af0531056e28a86f1025a121401e8bd5063e0054098c0c1041d02de28a801d046a02da077c0db021902de00d8433087e00f41068515090a12cc706859b16f600742b7828505020584027811702422f54526812d05421bec2c585b107b500f624285150a0e142c298812d063d007628a8131007a0074242874d0d9e12ca00ec03d0a2a15bc796815d1b4204c45bd828903ba057c21e84330b2e1c0c51c807700361bc4043808d045e23a40fc828109b202dc164801d05421d0c2b9858b07960eec07783e502360cc41a5801b043209dc0a585a9030e06340ad8ce319ba079c5bf418d96aa31b46378c6918d60154066823b00e205b42ea415b83fe056a0c3c5ed030e33f45c881e71a05061e0bb818d01b6043455985ff03fe33b45c280cd030d06365ab8c7703ce31e20adccd319aa079c5b940ef8b160f2c07788110e56063442a82570b560a7c22640ef869615cc26c801b0432056c077821504c60cc635882e392b6264c4d2890f126e33144c242638b5207fe32e826303fe16ac14fc83d124a262c4ba8201861a13fa077cc9f191632b465e8cc100b208ec0b880d100ea175205bc03d0ade368428a8f2d02ba04c42cb8703003608bc140808711d208140468b7b02be10f42198a3900ee12cc2b384870402102408d80ef016d080626c812500be00ac08881af05da075c14f880b04010a7e0d785a90b560f9a10acda917e6079c6c0415b9f4a2ec2098c03d0a2a15bc796815d02be10f421985970e06368451c80770092226c7058287037e15ac2b482890516021c3a688e90de212ac09881250812056c00e82ab05c61d0a0adc25f1bfe0de2098c25f0ad215ac02f8abf022a2d3c17182aa807b28e428a856f007a10f42d18131136a164c21e89c10746273c6738e30826300f4098856f0a2a10f42d185610ab2164c2b18e4f020214541db8ef509560af4647854106e232d2098c56f0a2a00f421e85a31c6201242b1843d0a2a056c67383b7037e12ac15f89a8807b01dc28a856f007a2dec098859b086610e421f815d042a0ab40258e8b05923834014848705360a7c25884d90d9e021c11789cf03f2091c37d85310b622afc64682610ada15cc334861f0c7219ac1988a73163519a62d485ab129620f446388610fba0e6c7648668842b14542598489090a08544e7c22f118b091c10b4215842a15a406a8379018202fc05d480b89aa1ac62c886c30cd616b462845af903206cc430418d8b522042098c51516f628e403b814b0ade168c2b08e57136a12cc74589c1136239ec35881631186045c0b689ad01be202c234818d0bfa180c2f585bd026213d41d18219010e08bc1298a8303be16ba1d1c5931cd20e8a405c5590ac604844e781af1c5a0f7a358c5931016339c7068091042a0e8a01eca390a2a052c2b7889b118a10e438186b1136215844de8bf9007a12bc0ad88c302da26c423480490316392c2fe89b90a7a32dc5968e65047e065c4eb8219139607f627b81fc918b012451c8515118a12ac358843f059200a40df89a9810e23a2358c4ab0d621b3a462ca390a2a15bc462815f02b6168c2ca85590ac6048469389cf035e34140c183dc918b28e401e843f19be021c359caa519ca0a3230fc6310d8616444698871134622d412c8e26866322fc46288b90d6622f214cc94b124a218447d8975118e0ac4198880e807b226c02485150ade168c2c98595138626f44d4803d1a9a06fc10c80910de227044e582391c9e)) (q (ReplayFast.packedGroup 6 0x58a52fc153029a306a4f5c249042d1c961ad82ee8e2710ec1dc46ef8566126a328c65114be054c4f5465182a205344f746378c6e05440a68c268c6f30740a98cf087fb0ff460443cf879e30022dfcc0d18fe053c645446798f6053c64343fd9912053c63e43cf98ee053c642425384a6086c0f08c3a8797078460043ad836606d443242f781ae2ae2116c75f0dfe06e4384419b9e0e030a050c1e7188d000e722807f0006270473a80a0810701fc1e5808317520be46a14083843a1c9417c8d388007000c01bc4351e15000e0cd800317122de4234822d019206442fe85c70bfe16fc59c8435195a0eb423c804f1c8a060c01b8289010504362568a6c81073e141a085151bc2008c1654037886a0eb423c835d03063e141a083a7009e073421483770a2a14fc29d85191d6a0b2c0148023004e37841258467077600dc5fa8713021a00bc041410d80fe0f2c08682f6806f06c431b8b6f006d0bde5da82f91ab1066e65683ad074e2dea086c2f706061c945e94003886a32b41d6847906ba0e9c03f857100c60a6c7028deb01ba116422880031d9e066c0b240038ae2000c000829b086a32b41d6847906ba38141d38deb009e03241168469032217f42e3802f010a0ca4165848301ca020c06e806300fe04341e7802b1dae1bb21e7c3cf1bfa0f2a086c57100020a6c1ae8e051bd60ca416580dd0776018c0c885ff0ca20e5c1fe8ed7005637f464e4003995a0eb406e83bb08d208b406481910bfe19445598ae11c8a0e5c00180791d9e1bbc5be85a907f9000e21a8cad075a11e406e845108b237ac14d835d1c0a018c234822d019206442fe85c70bfe2acc57083a71c8a15c40cd80fb00fe059406e829b06ba3814031804f019200ac086816f0005043614d8063009e00ac06e835d1c0a26b41e78dfd006e2dca001c3bb021a000c06f808307fe0f3c6fe8b87043e2e125becb7d171e05bc5c9c0df0219066e02780e3033638f25c4c22d195a2e2408089ec971308b465681010f612de66568435009e15c46f18595066a323414e85a30a1e0b2a5b7ccbd03c6018417c8d6495c3045c6564713806e2b845d74037806e18dc389808295c32e945db8ec7175919ee5f5840d17cd17061f8857909da164471c8c90834b069426381d8845b08b465644a98816050a116ce45029e08b421a8571075a11e40c1867b1e5a0a247c284a900f23782254c1171f0a0d040c1804f019211a42e0816f031e180c2de8ae109520a6c7c14ae19712334c5c3807b1bc119ee21a83ad08f2052c0e68571045a0324722814f07fe013c03784690b460d0408b85c102de063c2fd8b6f01ba12a45c58a6715c112a6027867b15c20be42548b79059600a47d5467b99fe19ec0f38e4f19f52dbe02b8341030611446f1828d046e093c2e68a670a2a31ac165829b1a1a342c1818b8a8b8333245b785c106060a6c7b98cca96f32e3c68081ed19f12b8657082f905ee2e4a570cb8f05f6344233dcb8b19ee07b467f45c196de332417c8cc687ff1c04461422d998210d465683ad08f20e9c0a780c91c8a11a41cb8ae1022e08b45b78cc9197a170433d83ff07f60eec0c1834106ba119c6628c3f085108b66608cad009e0d040a5807f01c63b045bc851d14da08b25bccc6f0b5231e2570ccad075a052c0648e4508d20e5c0b78b7901c6063c2ff86030bf616fc32885bd197a10d423c80a302fa050c570805700de11a41cb80dd1d82335466e8bd717e22f3c1a682390b9933761e083fa99ab2f4c5e58cd3843a08e41294cc58a3a16a46374b7982de04240a780c916f2063c2ff85bf0ca232f41fd83bb078203745c54cc1886a39140a78cad075a11e40a585711e5a073446185a2997b00bc0344b7981922e3c664802f02de2de40c74cad9c8a327e77a8435080e11e409283b3030203ae0758114991b0d646574c798fea020446c4c6f8fee020446d4c6d802631b25fac05100560af45fa4c6d804e0b2a635c34d06aa343a634c1811bcd1f0e3ce81d10f8531560d2824506292dfe2878b7e98a314641174b1986362c62625c24d03b930d62298359084530a60798ef697eb01440e34bf3891a0b942694be986b214c42824bdf9bc63a7a5eace1f08210f3e1e883cf03552e462648460818f035c02e8183018d2dfe242850683a710bc0e9464b8cd6192a390c48b169d0026004872096f710f47094b799c8201a25abc2590b712d5628c8540969f144c6fd4b4d899623b227fc50d09fd0b0e28f82c29693140c5a44b298a36397238bc5110e2d1c5606487148e9b10b43a6486d8a3a21b258dc42f1d35001e02b8006954b00d46144a8582de03ba52ec0711efd293607989f0940f013c16443c7880e0f1a4a4c40708f123e647c88e307f225224d4c087046925f603b807d069125be14b8bdf17d22fd24afc2e70a6a2de2069c0d3012d24f624382bd095d231e4b8890f07d2256a451c4b50962121c164487b86fe0e7a439c35906f1215643d885487130e141c48e3c90db12240dd84b090c32d3410b483d8a5e14dc10b481998ae228c4ba418d89120632405cd5d17ea078c6c147dd8a66141a111c1fb04451d362288e9c8d6307ec5508f3109f519a64e080a112f9187e2cb87028bdb18b436685908b6314f437d45af857a0e1c1db44ff8a5e141a098c19f02610e3e2c4838e892f01e403d828687cf) (ReplayFast.packedGroup 6 0x1c343bc82570b021aea111caa10d6e088a224c15118490bde0df8569096102c617b80b087fb307c1fe40b18bce02c43b441d983b22d0c10d8b4683b3087410f8ba8816302cc22485bd016a14e401081d9097612f4058444985ee179c22480b1097a1da2058c0b3016a02c403d8079097214e43128650897302cc01081d9178e12e43b4465180fa01ec53d45e7816602c403d80790bce157c05d45e7816602c403d80790c4a02cc01084d90bcd18962b480ba8bcf0c54269444980f22e2c03b8b4b08923b3c376814f173911263bc875f138e02d4058807d0046004403c87510892194c23184311dd61cb4167873b056e2f6a224c079171601f45f5867b08921d1c3a085db871610aa25dcbef09762ef22e1c51b095d09be21d82bf04de2ca212fc485004e082412f8b4f14fe0a1c1b2813f063d16f603d807d14fd131628e82c514610e6624481bb16510d1e2d4896a833715bc2b88af10d8e2bd207bc4c909e101a62d4884280bf06745a6403b922616a448a403183360f94078859f0ade15c401d812500620e6402f806908f20d1c26283d301ee321458a44c590b20fdc41d425390b616a442c406980be15c4395405f80620e641f280f1007604942cf806902d229b402f8253098a3aa4046856f0b7a2aac4e481c515e206740f38ac88b7b15bc2b882c6898b15bc0e086cf1555094e53681b10b3a094c3f5822e84a715bc12983f5127d094e0db81b31029017e75780e9068e017c2cf847901aa115c2288743016d01a6034803b006203cc12984c507ee27b2262c1b718d5094e07983e501e20494129825702121f542c08d7084a70f94078812504ae042412943fb86663c642514069806203cc1f280f1007604940cd859f00d23abc693879a80d301a41fa85ab116903d62a4826480d303c41f280f3024a0d1c07a859f05ce11e41e980f7152e277459080cd05f201a4720819085cf22940c2c5a9114d00c61f280f10076049401881850ae21e320c2c1090ae20612129c57b1ae106164a5884d1982222c2bd82571ae1060631286308147079c540403187ca03c401d81250b3e15bc2b884790146061446e803113c629dc0148017038a26ec17f8aaa80630f94078803b024a167c23c80a30ae21ccc234803101ef060402f856f0aa6153c2788de10a7a092c26b40a387ca03c401d81250b3e11e40c0846900be15bc2a983d3068e00c4278853d16da092c6f040318076066c54b89dd164200c406682f900d2170c1fd403b80760e64051839901e2167c2b7859d14721ad40b48e45155603dc50140c982a6014a051ce45151500ee0cd83e50ade153c2aa8801030a00ec54b811907be13c42648a8103c22a1a01dc0a3100204640c2819b07ca153c2aa83dd147200ec5088a5b0192035c49480db06522a920c2c56f0ae224ec0db884a807703c42cf8a3902d215bc2788571035e06c41f2854f0b3a15541ef83dd09920b9c262803b13d203de0a9823500a500ee51c8cc10076017406d8a850bc2179c2ed85bd01ee19440c2815302fa27dc06b8c7d13fe3ad4129480190021ad408c8a4101b62a142f085db147227cc01a815301ed1ad62b78043038a067c0e0859d147208c2051c46901461ad4400ca0b14f91ad606b89fd147237c44f9802d023203240a981891481028e1f2859f1c8a035c23c8801036203c42cf856f0ae2167451c8df102d208d400980530ca2054c051817d14060d240a186b508a206dc49d4801836239142b785710b3a2a2c51c837313de2a1c11a86b5044206dc4004cc18ade15c44a381b7109932f62d487ba991701440e28029059932161b982c698ff16a44734c7d848608ec5844c7986860b1a63bc0d506862c1a415c47d105531ae2b7886501e61f2222cc59f08b211e23eec5530b3a1f72623c0f30f61213e2cf818308f11ad62b785710d6a213a4c3c7c501e6252a49fc5710e5615bc49c81b90f57253c3d5898691ef0fdc49f48e191ee1eac470493f87f2251a475c56f0ae21b1a1a3c557092e3b320cdc19b073231aa0cdc19b068e15bc475896909d623ba475c56f07ee13a447543478ae2311c49f419b87ca0d1c26c8c6b09be13a4275819a8e3b16ac4d1419b81e21c74420871f120e03cc3d8859f02d228e409281130b3a03540cd82e7018631be29b85408337154c2a7855507b21334269835d0a6e066a1a3cc6b01e215bc2b8834707ee0fcc1818865130e03cc3e48af314720dcc16389c8868f15bc48183e518d603c42cf856f0ae20fd42718c6f18ee0f4c1a381691472049263bc3e50b3e15bc23c88f698df13641f280f10b3e15bc2a9854f0ae215541ef83d900be060447b88ff068e115c26684d302d214dc06a819a98d715bc2b88c6b129e13b44704c6b8ae213a427588e4988f15bc2b884e9127530ee12c8c2783f609fa60dc5851a612fc6625854095b715c456d4bd7836e095c78746598cb2135a5e7c3c913b51966125865894a700545294bb7808e026a5dac43b057e0ec25d7c3050c96042a5c7c1d104b609c25c4cb891b8e2ed25c4cb8903ce078c6a44b899a6e07b46b34b878b3208bc1d14b8580aa033c11c80a496fb15c42ca842f0b45062606d816f0311034e2d08230807f00fc0694b799dea10d4200804f076109e612d827896e70e0477644ff891613fa5b7c51b09692b8621e83b6957314bc57b4a6d8b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x302663b82348ef32b4c60287790249301e3dd83f70f6530160138017020d300e0fc84fe980332947ac4bff82560dfc5eacbd50c1d0f861f082a707bd2ff641a87a701e622fa5fdc05109561b1a5f9ce0d04592fa61c18e9e978f3b8413441ab8abe155c2b2856b0355226653684288aeb15ec2ba8898977316a44b34bb38b5625c22c3c58d0b0e22d25d4c81913092af607d81030055130e2be84c28b1f2af42c7432f887a0cba296c3510a5918962b88624970f165c5c34b8580e62e125d2c50d17d10cc62b383308cf70d347c0428384520a0a239c4730cf519a673a8668974716245f94ba18a3208d25bcc42f1c2d2aa62878aa89573143455c49cf87062de20bcc1791cc522be21a88ae8daf14644e7433187220cc21d1c59707450da6282850b06d21b5a5ccc1c1038a067c0694b93809a38d20b9c17317252e5e12581dc972b146456d458f8036147c2c74b8f8b0a2e3a5c4c51916f72a9411a4b6b86ba02ac2324b51880e2dea5a6c47d1835252621a8948968f0afc5fc4b4581e60e82261c4810a46130a5a1c43b07611836039860c967707fc22f4b1984b209a2563c51509612af6288858e85b7143c16d45b784b616da07ac1b90d2238dc07a849c83fb07f42b38b1886770ab4078833a954b07040e2851913f12a462488a7a95030adc12a454d88fa160c2a6425584b2095238bc48503fa146c16d8717009208a436944c7898e312a53bc4db1ec129b60a0814702fa108a0d2c351034920e615b8838877b03cc1de4a31869e3aea504c165008e058a342c51916f919de0718142878b011c04a432f865e0f142018970878b0cbc21d8937065e243c504832f085e10d434283e5132626144d1830d088a0e0433b83c48d0b282419783a9085e10d44c98985088a1a141598bf9133928264d2832f886a1134217843b086a0cbc2d683d4865f282421a832f0fc91bbe0db84e9158d13f62748904865f10ec21a832f09c316b4493432f87520f942d684350dde26245fc898d09fa15dc270881b01020cbc33086c50b2113f621a86ef13122fe44c6857709c2120432185a10cbe1a9419784fd00fe07e41184a09886a11aa377c4e7056611fc78d86ee93df20644c9471188aa1c424f4c5111f0d127e0db849f04d524ee1a28a6691bb237449d8b9903c6346a49dc1ed03c22e5a46ecd15172a079c689483b90761642445c5171bad21f669a81eb176521662c98e988e4314bc390484d8a662a4224dc2b70935127e77c849e907715d42bd889e902b06dc787479b89923a5a10dc359067207520f7c1ef18b230e410d8c4e8ee715bc7b4468d8ece12043464685861a1a145b946a987062ed225fc4031cbd0f060798f4f0741088628e84b2843f07ec13c421d8a26082428541fd86362af2005c0d1001507be0f78d89043e35220f7c221043a34fa0d2c2931d7101ae1428ec11d5638f42198750800f30140fe8c05000e2cec0f68e4f17fd018e03180c300460baa003c00703dd002e11e8e48800f301400380d71be2005c03583c0800f069442c84d90f36304c08c8bfb17fa002c607835702de30246f483c3002a01140038c07097e0a4460082e1096e076a1e5ce9715a60a9429f8504878320ec60042db890a12ca0fec8151801017612081fc8017002c0918c0c801707bc6028e451416035c1ae8773181201743548c0705220bc40058c0b00fa030c0d28bfd01a22ffc08c8bfb02de0f0416d8355182609341e542db800e0b6a005c7731812301c17881a517fa034403a834d02322fec0b783c100151dce3b98ca51076300426481ef9822035c4fe81ee8d53213460086a910762cea354c84d0d5230020d5c1ab042d21660688bfc909b02f418a8015015637c405e8315033a2ffc59d81ed1809212e0bf81149077035c4fe8bff03c23012035c4c900d60baa11bc5a918ad069611b8239047608f46018c01034a304a0f7cbff03de301240ac1e103ce2ffc5058b3a90030cd4646479b8a7a30423bccde50ee7005c6f444bf897e0a441aa82e08ec7396c4f34751810e05a23a3c1010ed51d063b2865d01e611aa39dcc93194e086c65447339052206c1fa88048deb1bd4396c5a90e3716b440d4711886621f2386c047020d1c262b7857118f108b6027810680ef01dc11682328a5b0904296400b85be001c00582da8ddb05ec14340a181421bb45a381e916891bb60f581f31879028662c80a116a110660be841902891aee38d8f5717451ade09184b88cf703541a28928838f3d440e38b6b03ce328a0e3c1c703d22d7225ccb890d6e12e433d8b890d6e12e45d446b7971207bc0f881e5177119ee0f48ba4892f1434299854085ef3a2416340b19db6136405885151d9a004401082f7092d18961c18ba08b7f02040798158816302c42d486250ec50f9e28d83e687c70f8c2df46258162139c39143e788760afc4be422d802200840e240b181623b720e3c1eb03e63262058c3730e5a3b6c37f807b0c4a13fc3b980b100fa01dc00880211d9e1bb4040867b0e8e0c346248a0903f61c4435b84351e5a145411681c707cd1ade38486ed00fa01dc00f80110e76041c0798c0a8cf702d401180790e9a0ba2329c51f1bb5189605880230022008400f8f44899b157c2b484cc8bcf020419944bd9de631d225dcc2319da054464144b983d607cc0f88d2a816302c40f881eb0e12) (q (ReplayFast.packedGroup 6 0x7428a84d910da2d545e38e450a6e31dc118886104261f741648e0d17e62e8c425828b0502049427c840881f313f464e801d0906136407c85ba81bb037426845bb89da13f464e848309b2391c51d85bb07ea0dcc2d488fc8b7713f464e8bf9055a007424184d90b862dda07cc5150ade3cb40ff80f91c8e382451d828b0b752f1e637831496ef16a42d6865d0a020f04464494d8b5216b445345c39c8e253215dc2bb0b852b7e024804d02d12a3e2418f4b0536323a544c2bf0b852a0665483c7957a0f1a25acc09096929ee1bb8371157d25361b98a3a91db23b42a043ef929a0fbc4a04a3b8a2a3db454784b094130c9c11849cf8ad203e425846a988061aa24cbc487180125ce1ba836f018523fe2d484ed16ed1f7619f8cb28e9b165c65246cf886a15c40808407189e12f463086cf02d11d2621685a289c713a427146d98db225ca1b1c1d306c61b52271c4e3132d04de21981371e411bce27484ed11fd1b561c2842f1132038c21446c58f96207c040892c89fb16a427e448f8ae216541c2856c858310ec1c38ca9157a0b041dc43b3891e0eca349c46502fa10a21d9c567091a2af41d94687845e339411844fd89da13f2165c9cf0595169e2d0854085970b2c5f44499870a12622a6c0e3028d0cc62168331113112662b8859513ca28ea212c37d01e62f1c1ce412f871a04ba0fec27f121e220436287490f6222dc487890303fa109467488f2884b096c095860f0c7a17dc0aa88ef08960e0471041559dea10045f480f102a907f63d8825b11ca1a1c47988410de610943fa8ccb04d2188c740860f14e6049c0fc81fb0e9a242c0fe84ff15bd109634388f3085a165428c85a30aa6153c2aa884104b6160461486230c5a1b543178e8104e2183c53981cb024e07e43a68425085231444778443061606c41be854d0b4e1264483852115ee242a343c25b0b0204ac1bf860f0c7618f4349868708fa11fc3ee8d988d8b09fc48786c50e911f965448a728fbb241c651890a8d8b09fc48187dd189e1b123eec84108721f7466a812714111f762ca88b71082220412d800f0aaa1c44146824f048e2d5462887dd09b206c4787890a8d8b09fc47288b7108223cc3f286c506e6116a3f2c27f1206210421c80f102c6049c66a80b70fd6172c62846c586fe36744f8427f8b5209fa2dbc40117d109fe4418a81117233e43f2827f07ca1ecc45c85b71a0623c22dbc7b319f622e213fc7b3120a22e42bd840704fe3bd467b8be901e205542f986c519f909fe48288f104fe33a447a427f8f6622e42bd812b0702340412d86390aa216dc13f841508f611fc0fc830b14f62432681cef519ee2fa4078860f0c7a17dc0aac1550006055a67dc94919d2110c47a812b07022f5267cc7e511ce1ecc4828cfb07d623c467b860f0c76189c67c4cfb91ce1ecc2bd8cfb1a031b0c67ec4e90b2133ee71b8cf99852210a67bc12702561d3447a4a0986e605945048e8c95032a04678c5a90fc92a0662785a9150133b60fc8c50950322e448288e709d20dcc42188db036e2a02675c091087e0592674c42f070a252420381cd085230fc18d8b7485c7315417148838b52220a609c5a9120905e621c8af302c628e40bc812495ef304c57b4ce58092071224cc2651e1e18a426c86a309322d52671c25714ed23fe27188fe83232e542b8843d0321337665483b299ab22dc665819299a730fc6904ccb908206e43fa4cc982f6058a627c43d16a20404203847901da058a004c009189d30f60048c3c984b00246124c4b8012312a5c9c00917252af60048abc86d300241b44a9180122a42097c009025d2136004884c8b6700242d94cc780123892528c00914a12fd60048bf48b4b00242d2474380121d0a27cc00909f133160048eb4998300246f04a8380122a0a061c009018500ae004802a995300246e94ca78d4a1a72652c439001e216409a4c1393b6135a56fc8d911de241c3d8858308fa304a321cadf084d12662908498862f0c5c3214ca386162ae21cac025072932666dd8db5081a341a2ebc56f0bad311e04d8f11008e0eda5afc09b1e22012416d445b91ca116c481449180121242379cc4711c9175e21886f285730ae45a14145850a0512113c1e1137d064642c801a831732642eb8b5e813b064404e818a835b02041134009835a16a40044c8d89be3d72642c42d10b1320e2178e7298f31aec0a980a098eb102c18f4bbf977e099a635c09118b3147c11a4bc183da2f0209cc1b10271315e15983fa97730acc3c8c08107f51b7e2d4832e89a7134c4ca84eb120d134e27284df120513362b4855f0aca15ac2698ceb099906ae12381aa8d73146c15f843b0dbd12f621e83b884eb1ae413a44bb89120674258441d8b521e420a6c4bd0976054c0a68c18847308e46d282411b0908e611c823d1b1d0a9e20e8363054d069619481a492cb2ee44b245758af215d2627cdd3076d0936126831498972af41da4c498b521eda61ec5950ada30961c9839100552d3e22f822d0965262610e8365169d124e2898493040e141a35fc2090d7d1b6636c8988934326842c84a478ae2291a600cc011be91fce1fb83f50fe5307e0da8d62883301cc11c8e48839b03b40e684190765304e079837d056e35aa325c3e91c1e192c1824c11976a159c5944c0f8706100c1d84c0d8902306a605c365063d) (ReplayFast.packedGroup 6 0x15142bb80f90f3d082e71b866b168a0e6c105877c8bdb20c4034c5ed0e6a17b462980030bda15ec64e818d03b62f0c39f82db074e3c4403485910d8619ac396473f978617b4001818d00d232740ed856f0f4e2e8414784b910e61b5c2cb873e8f4f15ec2c886c30cd616d4396c5a910921f84421886b194202040e8885b080a310a034c3f700d10e9e0068ba118a2080c1d345ed993a000c5e185ed0b5215ec2c886c31c6e30a4360862f0b761f3a2f6c5ed0b52301a2f6cc9d1852188c2d4862f07ee24242ddc1d111bd0f5621684051d09057e0798d9d1851020e0e881b3010230b2001c0830a3a000c2d685a916fa32745d08c51147231542dd815f129a11344c683d503a21aba2ddc24705b608241d3ca3f160d03ee2bd85ed19b5020e00185ad0b52206c0018cf1000616a42d6892701f6020c5e180030b5216b44a681b319b618a4294866308d6327409681f503a22632096c2ff0bcd03ee001872d193a000c5e180830b5a03ec2c886c31c6e336c4a640fb8aee15ec45040838e6a000e21a80030a3a1dcc2b08221045e394c1238b070425000e64e8435080e0ddc0018ae51be2040c1dc40038a2a15bc21a8f2d080e0e9c4a4835d025a21847668c9f01e2040c07d8cc712220ab46f588350f4e16a44f886290c46198c7408003126a1edc48e85bb0ff9000e15683330006237462a80831026326c41340838366020404187b28f4f16a43d388770fde22f42f38ac319b520d62d4883510921f843ca885f025617d2333cac30bcd0e9e2de82db0b920af41628a811c8a327c1d38c9d0b2615bc29e8cfd16fe13f43334d0581e61e92681c10b0f8134060be80c28fe716243f9432382360c8a67ec53d1bc61bea5e1c4d90b9202c243ec9130102200a0f8c4d905c5079643e81f103ca2f0a5eac12b17a90e5629e8296834f0e540d340d39736034a5dec4031cdd1d2e030874b17792bde2458af68cb710c432d4cfb925625e4186899899f307846c14c27861a1b8a53fc30b14fd265e28c80ad048e309c19849218b5a2482004c997001133de4048081122d202e08e880a99df350469681e7175533a608a8124828302fc0a04cd589b22aa40584ccb92960adc492445b93de116a63dcc7b133118de401891301021ee2233c63708ce001a393c4a10e4e11f44cf4ca5840e08ba426c84d0a0d25f601182cd12f926b628889ac8cef0a1c3768676994702f410886ec9467242c46c830d11e51c4638880c28a0b3a5c519850498f7232c0fd881c9753255c4a9852312b521be43788d2948f11f42608ea5093923de2ae855b0555238601f81688f57238447b87aa93df27bc4a782b1056a24aa4f7c2b3056a244a3a4c5950e9126b62c98a468e171c2c4bd49478b1603923edc7db0b52138248fc5ab1315206640c89ef175211144b849118a2a12ca346c58103a21a32461c9470562247a200c2b3056a2442165c4010b6e0a6c165444985ca1122442c5ad110918760b6816f118618744d64c1b9b96306c6c84bc197822e0a576c58503a231ea4b7c29b1c090a5e4b7829715da28a263ccc79038d32263a188c498f70c343464b5d88d60e3e1fe8b8305ea18dc0038b5d029e31ea097c38f025e00aa643ce971e861bea5aecc8705ea32225adcb5b03c22d72647c027059931fe45a85ab1149304e21e843f058d240e609890285c714bc55c82e309fd31be73a8e53064d278e4f184d6953b2a744dc4bc1829a078c1e74bb188760d22284c4ff16fe13c2248c5070a1201f4248487390e63d8c7d18bb090e735945e08d32866f0cdc4394c4199e2214a613c3450461306e27b8dce94530a5c5144c0986ba11e25c0c96912f2112c4ce45af8a36291a060c0c11cf90f9e158864a873316545c0400984de0f9c15f843b0a3616bc50d804900120e6436944bd820212f2600c3e704de2ca407d8103198d2fa62b383b4978f151c1cf4b4388060e0c5a1407b8902148c60d40778a3201ec03b4bb587ee0c5a5d1c0ab01292e0628e856f1ea52d462ca8f5294a3336c40242c187ce0e641608bb4932f0afc64144bd887205a40468ea916a2101c79584bc92830e145c081d28c4b06dc3eb41058906189207ec10501fa331a49cc0ff03b91ffe29184fa8b0f120c4cb44d38de6134a2bcc5790b0d0aee20e8bec828b05ec0a24281890e0aea0d5c28103551fce2cb8a508d1b148c346406b82f601aa14cc50f05311fc649c87f10fe60fe43ff46d58a3200da047c017011e013c50d43638daa0c8405f876b06c5239e2d483eb928223c41f588e692830fc41fb8940826f02ac09b4ab784b6309a52fc62d19b506462cb819092bb1b7c1da46d992ba1b621f7c3ef07ea2ada266c519066111262ab84cc879f0f3c52f844919dd0b462bd82d096ef25541fa898c9413229c1fa889091ff060c0bf83da906316a441844fd88a225221e3c111132d0cc6504822e81f303cc62040b191fe02c407c833109fa147426c886d090624f42628ca9078e2dda2e1c5c311d1218636a8e788663136427684fd01f221845fc8c9d0362145400e8b770ae210d479685410a6a04b416281bf03fe067419885a911721ecc3fb890d108623d40fd812b15312dde2768cf09477147c523486189062a222e1c0d5046116ee0958c3a877b0ac41de44d1810203cc00340f989da134407c8c7e89a313f464e8bf900a2))) (q (q (ReplayFast.packedGroup 6 0x12f400f82650b5201a4001809d12a210e46288ba118aa241451c87eb054d0c5e21c876f1bf21d0c1ae8ea2854f0fdc6fc8872813b000c3e5809d02f315c421a8c61054d02764a8840109a101a62d48265003e164c289809d00d20c5c0068adb09c205e422b431780d216a404e8265003e314400681f9062e1a1422b852d836e2a642d685010256347222bc5ad11910c5e270845702f306dc12a82b70ec901a600f817904ca16a418b801f01f6027427187b7117a24540db8a4d1df201a2271c457036e17b412a445797fa22fc0db82b7174d0c5e006801e813b000c15d85a90006007c289859318a22e8401b800d040625440bc828f013a0c5c14683e502fe04921e2cecf087230d438843b389b2138c058852f16a90c5e51f83c484cb197413285a90006219c274884910ce1b3c189c84310ae1cc45da42658cba16a4001886709d2099400f42a78a3231445d08037107e0a3c54e89c084cb09946288ba1048e06ac15386d7051a00545d142a7851613e207dc57101f5099628985931092000c4338c51174200dc0068203051e215c398828d062e02ac0bf83e5078a04920ecc18308c905e638c85130872003411782470fd60a346fc884e826f0c344e540fb8b26144c7504069971a128a00fc01f00d202c424581f080d3000c00f80fb00d210742d4871b0b5a218c49388a719b62f5c31489910c2e164c27f850d03f22b6c32480810f8d01a607d80030b52107438d8765026e249c4448069109104de15b85ad1e12218c4538a5f0d3104b677c8f7481f7000c00f85a9062603ec096840700a6307c21a8377026e05e444488490e5e095c5eb85c1076624d448c84ff0a5e0b2c62a8b6c82f30acc1fd817901021e9209bc94906ba1c8c09b417989460fec34c81790c5a20da096c40712921fa43f08bd7104e2ae41538c3f17bd03ee18985a90006219c455881f04ae06cc13280fb0c52185c33183e5125a207c21a86cf0b6a1f2c3628905044a04b408f81d8862716a4001831308ae307c2968003058e180c2f68aad1aa62aac29f87028a5b1fa43fe88050af60c5c1fb87f6862716a400184570a5a307c18986c30c0617b429d83e5080a15d42c846039112212448a88db07ee03ea2f6c2b717b114ee00182c70a5a307c6a78d17180e14ec618817902a6320229dc28f013633bc00a877e86271a4407a8313094514b63c387e90ffa1f8440280f3056e1bbc2a3815e88af219c455881f12a203ec200c3f712090c4e189867f10890c4e2098838803f000c379801f000616a420e81dd8b5a253432e898d1b2a338a0bcc7950102212200fc01f080e014c2da85a9086a047c64f80f103ba307c20081790dde320423e831282f3000c3ca8849010205e2200c8230fc211f437741dd803e014c2da85a90006219c40f86c5036605e62788c38823f391408e83b880a704040298c9e803f000c379801f0006047c00f85a902f1069e06b88e882f316b44a6865d01f6206a08fc5ed083a16a45bb8c1f1d4d02763e584d110cd01f620088c280a700fc08e8af2803f007c767807d00a60f94751837706e2143c0be87430e523c7c0bc40538006007c27884d300fa014c202858b034e10e408f84b880a710e40a584691d462ccc5988d2906ee0dc46f78859013a143c29d81d50c061fac6e78dcb0d1636442d4852c803f000c32f805307ca134c27885a907d6077422b83770c86007c09bc74304fd014e09b858b000601f427880530d6e069e5f881db0b3216740d3464387ee301c4028857122a25446ca8bb883bb10140a4837706e216a400f81dd02261de41ed41dd8186093c2d3401f8042004400f80230e463d146f88a28826f1014001805389a613c4029407d80fa0f5447380031d9e04dc26984f103ba0ddc1b884278186092c35b41dd9d4635746608dab049633e2029c5b500a501f61ea85b511ce000c27884d300a611d4216837706e201f43a18427017a077435b44278c861adc5f881db00523dba03ec07900fa109a029cd291aba319c0298153029e330c6888783101600540ed465f80060b1a2f6c6990c5a16a450487330cba20dc15d45458706100c62543ef80c21d2c5d640fd8ace03f457043638b520fba14ec8611cf22c6c14e83628a8710f464a450f88723c821fac0e5169d0e9e203894910c20b7208fc11f11c10c662d485ad19e20fc44b3420b8b2610bc65940f98a7a2dfa041c50f0b2615bc381406987ea03ea001c01d000601a404185a91121020e0418ba1051e0c6407c8069193a000c0c681db0b52245464e85150ade25544ac881103a21d244a286f1061a1aba041c0690006082c64e818d03b616a42da80828633082c0348c9d000606340ed82db074e3c442d48083922a1eec402808312a9082e0018069063103e607c8bc3193a000c034888d0b221b0431785a911be07444aa40f981f22f0c64e800300d222342c886c90d422144305807b10ad03e65e18c9d000601a444685910d86197c16d82ad074e03e471b85a914a103e63c588450bce1f62034c0f907ee01a444140f9841617b40348c9d178603e462881f909a21e843cf84810aee164436186a50ffe1e92268c0f309a103e62f68069193a2f0c07c84d101e61e64158879689a3150c5328590841717b40018069193a2f0c16d82ad17e60e9c78880f907ee1e5c43c84d10fc503e610586c30b22) (ReplayFast.packedGroup 6 0x2084189865f0cfe18a434a8727125e208432389950c9a0eec189865f00a6254c33f839b0872216233fccdb11590e6e314862b0d2a19c425085470bae00c41cd405380a60c4a32fc2ad0b6e0b5a323c8210ca20c4c041899f104210e431d864719a22332328c8ad0927189c66d43c18f9a194415682bf12a6124c1e046518f9a0b6c38b81b112fe203c09583810c462a6470d81f914fe1052323c2590541190e21c8ba115be2e22308c2b5120d1776066827a8b8b15bc25985990ad911261b9845a875b1e8c079888e86c7250c48d82b111e5086e149832b146202162e28084834b102c22e419786c61f7a011c1b70045017601183ad036e1f7a011c3ad1039000600b8027004600a42cb85930b2a00046f4877f1372016410d89cb1ca6030446280b700ea27044de8b61170e065c0e18e47043201741278a83157e274c52c8e7b069e175202ec219137a16644eb854100ba12ac30889c3003a191c0d284cc843716542c9821b0cd104be0118449025d137e0c18cc4835306a44f842758702112c56741a384ae074413a8cda811718a434a84df09390126286820918a21afc34385cb038601240d18e0b152226240458f4685ef0bdc47842238366088a17bc5a911dd082e0de81bb0055071e06d89f481431454306835915523cf4242820b05ed00d635d8c79038e028401a85dd0e291836373880118e1180e5e087a30f0a1e4c3de87b10f9a06cc16c81d11a5d17b628a8a0b1c8a12ca2e9c907121e148c485457992fe074444e452d8a5a1b644b5453b803a070224dc50d0a81108623f82b70936108426c81b116aa31445d0852103f201fc6af8e4d066514ce09d8b51050f155c14343fd8ade0ff21f5c3eb118d14b636c870a8a23004c64744e99946050c4b143fd8a36375a11fc003057e2dba0b0c05902c107be27884d303dd05860cb823f0c1901ae035816087c7119c1f182f107f9139e056833089c7147424481bb096513162b384c519510cbe2d5832e89b731ac0014493920e0fa44a940e581ca041a21fccbf0bcd0a0614084891511107e65384fa85030a0455e86b886d30e142ca857113ca31ca1b0c36106d110061868c62878b320c4a543b78fa203cc4ab438992a603cc3e64363900603cc3c2431780921b4a189c91f13450b8e3698bb0854f00444be40bd817a02fc29c428389a609fe24582e283bb37f4015409d82423aa203bc077092a027403b80b109ce039c24a828304fd01de03b81dd11aa039c03b843f03ba04040b18cc90a860e241a183b683bb039c03b81dd0407024421f81650fd63c4a0eec1dd01ce080c00d85a908021972101c07701ce080c141c5111c2a1944132c289051625ca101c0e700ee144470a820301ce01dc2888e150ca239442e0828d02f610fc66480c1157e077442c854f1bba125408e8df907ba0d8c0e08265166214f4374850884cb2ad456a81e313a9081e18b8b1c8407060c1468247049e3aca0eec37300ed070e0148b6482f31b843a1407781ce125403b8571087a059c6308265189e1aca03bc1dd00ee16a40bc857880ef070c073801f0362077424a807708722b7c5c4807f010e0dc43a1827f0b52080c36182070af616441fb8c571229081e62b888884071a4471b8eef11661f5c30541dd892a039c0e18519003e0774101820709e223a2103c5191ca2082437041dd8b96164c03b8439001e2b7c2aa855315f62e245d280290926081c043853315220f1418f41c3892a059e0e0801e81cf13a40738283054e2f5c4a640e78b52059c073851f03ba10ec18987d311aa15c4468844d0b461d240e1812b13050c4e0ee89ad02cd077615385a902ce0dcc408853a81eb06c467640e781ce0a9c141844d02ce23542d4816703ba16b4245852f09fe23244f481f90a59039e14182a70b52253438d857b01ea1b0c0738590854f1cd4141c37302cd022e104898901161d0a0b3c4950506059c15384db0162007c1018920854f0a0c1538167003e06c4189825714ee248410185ad1e1e248a101c4ff03820824101815a86270a0c0b3888485070a0c0b3801f09ce136c05884d903822d5429788d685070a0c1538167003e06c42e982570b523c3c49a4283803e143418984ff15720704141820317120ddc2d98017030e10b43a484550fd6107a189c2a702ce007c0d885d304ae29dc2d48930854f059c2d4884882cf059c04ec01f013a07020b3c5a9003e0c4c15381b10b5a25343eb86290d2a059c25142a7803e0a9c2f681c0854f007c0d881c1054e224412b8bd714ee25644aa872109c50c4e2d485ad10c6007c0e08313003e17b628c8c6f006d175e15b839e8b83143405e8247109915e62d688628a7711ac268876489c3137c5a644bd885e250225ac3bb0af10ae61c382b888af147425a43c78b26175a1d9c483078d01f62d6807c862f0bd458840e382d2038c05b4265810e150a034c3f709a1007e001801f00d202762d483b280d3027403485a9062e0992200c1b708ae0964787844c862f000c20e81798b5a11345eb88a6813b0c5c0bc809d04ca007c0db843918a22e8451c87eb048e26d41468df9109e003a18bc179003e3b3c6288285062d05e600f806902f2027403485a904ca10043db8915126a03cc23f86ee880306dc153895917ae2242153c2b709461a6431687d71a0a09aa04ec0690b52099400f8003013a)) (q (ReplayFast.packedGroup 6 0x11a41b9800303ae027c0a7853d09de392c02a8d731a3e35846bd817104db08f459585fb14e1053e072813c813f039409e831317a60dcc001831317ce2e740688039138e09b201cc313173a0e245f5817103ae12ac5ed833d06e611a423c837708720c9c5a58039013e053c5b18b8b009a1e0a19ec389129108463e887bf061a1ed20ebc3730a2a075c2038211095e0314164800104db145413642118a2a075c2b0826c83af14540eb80c50712005c2418ad3167a11e400a843508720c4c1b982110006224c63b8a07024a2bfc5d088ed0c05084628a81d7018a0e2400b848315a62cf42b484790026005421a843906e603943068313037a0134028821109d2049414b8115017a0f2c02985d306790f2e05883e70b520fac60d40c5818a12c20ebc515079612bc1c48479086a0dcc451843906ee0c4c65d81bf17e6075c09243cb86260e2423c843506e6145445183770912120c0728371079604940df81d79db6075c5aa43cb8d3e32d45aa431387120dcc28a856f06260f2c25888930ac215a42ad804512922b5a189c31307970ddc4fe4313871217b42ad801d0a2a13bc1528567168239146f48041115e15a4009801506e6000c0298a3909b20394091823509d2051c1e5833d07c60c4a1f3c60b099e238c26887ae871315bc28a837706e20dcc6f785150ac200742f681830cd20e242da43cb90de0f041e58523126626043e88825025602040d98c18879726143ea8829141e04ac57343c18c16148c43843ad854a391c5694389998a0cc21b5c3ad105d0cf645b890b0fea210424086b0854b2b4c6f582a4863f120420f84c0854b0a94259431d8afa160c4b8417f890e12ca072c3730ade321428a848501ca05fc02884af002e2e9418f85b086271ee43de87b506260f9a0bfc4850a2a12cc258856f190a33f2072cde901ca11dc19540e5865610d421c833d007a121418e85930ade039429e8485174a2dfc1bb8cc481cb05fc2c580e502490cf624285bd0b2614542b785c9095e15041bb8703065610d45f989fd03ae11dc092432b8ade216218ec4850a2a0cac01e84af0b2615bc1b883770a7a2dfc1e5831d19890cae2428515065612c41ea8cfc865712ac24d8531090a125c01e85150a0a16f42c9856f055e0ddc47f80c2863b0abc47f42e3833e084212fc4310a2e0cf412f4265983e207c0d9886684bf099428b843100223bac4be4211934e084203fc07f07f50876242821d037606f412f831d0055024e50d809316e20b8a189c7bd05b21ec216bcbf11a6d0b0e21b801e851f0dac65a425b850a231204fc32b013d0956349845c849b0a3c007803e84670f4c4ed421b8816378a0a7c14f043507be0a98a951509064e25d824c82c328dc51a85a2800b1584161851d000a12bc1a186691be202b41098230800b164c2cb800502c206ec46241618aca15842ac85630a3a17141a18234800b1584161801d0a3a001411983431d61001628e8231003a086400241378c3a26c2002cb2d14160ffc4de89c11362272c29e816d01a2275c00284f706a205844dc40f587ca1d32070ca39026d014e3b48053119a1c744c5837706e21d0a054cb5506be1d0c65a80d50d7d014e43489a300a602a428e856f01c203d44bf40e181c2014c05489a30f9a14742b7812b0b5607bc0c9898b12a606c47508ba114720ffa0f7c0e10f9a22b461486231d0204ac4f340e1803a02a6189805301c202a42c98b95132a0dcc43482d7036e134c12a40e183de254c189837301c221a20f7c053015203ec18940f58e92247a070c8ad125e26541cb825b036e0e22054c869132a267c070895303de1a9c456825b132a014c48382b509e22d5429080a901ea357a0f7c8690c4e189445640e1933e09dc02985190d0a25fc070892f0de20c3418985711d42272c73a8c4f051d038638e83731315014e18980530f9a21a407089950c9a0f044cf81ef12a6184440b41ef86e607ba19dcef5067616da0f7c0e1132a0f044cf847f0c9a208402987cd125e02040f7897f061a1b8c159890683df208402987cd125e10d407089950782267c23f864d115a21a412b84fd070a311c5cf86150b161bdc24c81f903dd0f061e08373125d0f0607089950c9a22b4434825700a60e241dfc571086a21621c4c32912a60e2416b839b84d22f2431584a102ab19c45e340e190d2014c3e688210ade055428a860f133e164c24280e11e5a0ff421a892f16be0e24040864681c3183c4cf84850a2a0e6c4bf815512da0e0402987cd115a21a441088cd02560f044978b5f010203844a484430822124c34140e192fe1f34466812b070221a44a983891c0e001c2f985f10a9a2d3c3368e1b01c238ac20883bf18290f06029860f133e05544b683c110d1183e1cd897f115a21a402987cd1042183c466812b156e124c31d460f9042014c3e6839b12fe21a4456859707fa24bc040830d17c6336a0aac515073625fc1b9892f02aa233402987cd0ade21a44568f2d086a254c1bf815f0562241a0aac82100a61f340408869115a04ac0aa843512a6381c24985f282ab014c3e6812b115a0524221860f17fe18f44a985f702a9191e0038947169d0e6e21683338b2a32ca029c86906260dcc41086510c8e2654410892f062622b4330839b12da014c4a982d706fa0ccc41b807f0c562bcc33880f10bad0e6e32389950c9a) (ReplayFast.packedGroup 6 0x16ac3a7431d80ee10720ebc1d70e6d0c662de851d041632940154313853630ba172c3db12de0f7216ec2e509e10b364fc82348573141c605850a808b0ee40228cdc8557163425a8970853b0674672428197c235b40f38d9a84db07446bb412d825a20da131c2c7059a012c62c424f8956014455241a38b0a068a121c1b704730adc1cd422b846a010c5cc422187d21fe210ec21d1b660be45f2421d85e20bfc5f7421786422262086c3e50632239c08681750632239c0c18948821b0a2c1f2831911ce252421a811f193e040c16e8571086a3cb458d8341021a007a0bac6cf12920b740ba8b750539085618c8077004e0d1a049c43b0572002415f851b02062c6c04941d793e2277a0c5c18b0c8a2d6a0e3c4c91c95008612b8bd08023008400881be832716ac4ef408b88fa18940db808a82ab06dc135849f02aa18aa072c5bd01c906162638192816702cc2e041818aee0c720bac6cf074d047e091811e825f165c241856f0a3a21b4062812f0fe505460138c40827b009c429407b8eea2292006c73702a205d426c84ef114a014c2c2825703a209c431886350c721a8409e84ab18a207e453989df1326003403d898e827b05d42778151114a014c0e88181027a1cda0c0c5970b26098c319413d89de014c452858503a2095c13886310d4a38dc09e801d0f8904f677b8c290fae04f43b281b112ea16bc628822105b624940fc847b1dce263a0bac18102e902a676d80ff040202a4146418197f239145aa851d032614dc76d835f02a206040618b2512e603543b9801d0f8a31e41d78bf283032d545fc886d0a3a0a2c41e8231068608020a8c51d0e6e05445fc84ef007a2d5405885350a6e064c722882d0fba16a41008e45105a1dcc76d80c301aa007447e87c702ba0ebc63c417582ea2d541af851d049e14e42c98aa90fba23a20a8c1510e6e06140d8801d0f3a1f0c12b818111bd06160a884db0e7905460a88edb0ade1cdc0a581c709b2061410a801f173613341bc8a6901fe06f40dd84ab094a084c5d28359042e16940eb84c5055615b42a2858a830b1cdc1ba801f0362061412b81810b75085600285af03af057462041c78e6e052c0a8857716aa148422b81b1038e1d94079826b0c5218b435086cd02ea075c00287dd19aa2aa42c888f9181a21520ebc51d11d105d676d8174838f3b6c28e828111d205d60548e5082bb01a43b241518b5226320a7c12b0ec504f607880f3078903a63a8876f01e2049c3b140e5843a003205bc2b309d606dc3a98624813f33dc3de406396420bd458a40619652000a01ccc551c9e08ba013c56f0a2a1d2407281d709b20cf401c801d004e181c30585a912b201a4486402786e600e4001837106ee009c3a1802100223b6c0df402780c20dcc01c8003003a2e6c0eb8377004e0b4c19e84ef0626039428a8e4b00c606ec462833080c7000c25581ff1676051c5c183cf071e16a40f388430fee088c45c406180720cf400e8cbd03ae00741b98039067a13bc030866f0cc61a8c62480630b52326c3e0406385621ecc3d48cd90f5901860308c49056227b2030c5a9180e340a01cc33d03ae13bc1b980e500a600e400e80610fa21ed43d887b90f7e084415887670d56199464d406181ca075c01c837309b213bc19e805300c2018c4ab890b056226041bf88b1013e0e7c339862d1dee182a04fc1d701ca0dcc26c84ef067a014c01c806100c6255c079860a80c7018c4a18aed111d018e031836305620c34346888080c7018c2bc889d09861a7471b8c2910b9018e2918481061a1d9c69180630d5605445ee4063861a21ec320876680c30cf41b981d71226246c1bf84ef00a600e407289330a4612042be84d9108e221c0e882570ba100e61b98937121e0cf44ad82b1067a256c4c2837f003a1f54438815f116900a6291831e804f00e40eb84ef067a0c4c1b985150ade0ddc1b88725054a2b4c2528029004e005c1c6801d012a19a4157845f024a044c1eb80630ada0a24130403983ae0e241b980e500720d2c0ea853d02e900e60eb853d03ae13bc04f8053067a1364189838906e60394234813d01d200e402a815d1b3e368c6928da500ea28cc05b814f03be358403081d1048612ac7248aef02362acc0908ce1038e32aa0a7c0751b4a368c02a82391b0a177427b814b126626044ab840d0562192c5d7814f19fd057601c81d709de05740f681e71a32392c68f415d8072075c2778389042a07b40f3815d1aad085601c831303ae03a4072813d09de11a405b82150456079c6b9422b83be36345c2860114e1085602a846903da079c1368d5b1c9635ea01cc31303ae03a4072813d013e271c19e84ef09b20e241b985150ade11a45ce8beb17de2f9c5e980b7047a28cc10a84f71796077c1f782af0071085603a8beb12661db44c0895704f61034158864b02962e2c5d7814f842a2bfc1f283da81d308ac5ce80d117a5027e0eb8389013e053c29e817501d208ae06780cd1a4905d60ba834f06ae36fa0bacdbd06a23722074c3730006075c277838901d20f2c0aece4b1aed03a62b783730626271c001814f02ba027c234838903ae14f407480b703ce368a0aec06f00ea01c462f8d091736337c0ae822a81d3079c1f182431b4902de28a856f02e205d40bb8cf3199e03a405b861f15fd0f8e02a85cd03ce17ec5388d248797)))) (q (q (ReplayFast.packedGroup 6 0x1cc0c28b0b11d60eec027803102c106f60f581e9138906ee34381c0835701442b785710b3a07040e18afb059e0d0c166406380ca0064031418586060bfc58a418396220c045984019830600644e6418385e60bec4e441798ade206403b852c82a30ad4039413d84ca017209dc04f0d8d03d655086231d02087a039c151120601dc039408382f2122c4c44073908231040a88903036e220412b80f50a32243c2c080830b2e01cc479803711ca0dfc64680530e42242c09e837311b103d60a889030fea2204487858100e623cc4208257037203d4485847f02762364519827505ee04f4472833b188104f623f837f1b2d04ee0a889030fea03d4485847f108206e44408257121e1604041807311e6235433a88e50f620dfc0798a2281eb14340a88903108206e444082570106243c2cb807311e6324404586290c46014c34a8e1b09162ae40f8830b1e1212742a38f1711f600dc2244083827a07f2039c84101061fd40c18185120606e40d58c410276097c07a845b058e01cc34d861e81eb097c2b880f519a506ae0fe8185830610cc199418382a21ec404187f5120606e4487888103fa095c2c0825f11b21f5c31486230d2a185c31786f7035a07e42e7805304e213fc0f488151215020e4208083000a07f2041c18512160014481818311b2146404186851492239422d87b1084203cc34b86990ce218b45df41858306146410485331789060e1b98c408107020c2288c408107060c38f836d08a6020a0b2c3f70ec905061d4840880d315ec2bb888d05a21e7c034887e827f036c18840e381c60592097c5df04c5031e1b9801e817b10bc1c28e4703fe04fc0a084bc81531b0c71b85ad03ad02560bb82de80df0744417403598021022014c33113d6003600a809505990016063800516aa092476d851d0ade007422b82290426168c006833f12e62fe455480bc801b14742b780c7000a2d54124801d08ae08a410985a306be0614013806f1db60864054844106f22fe41cb893d075e035c10580d9006900160dd800d000a0af2006c51d0ade168c29e80c7004e003410486fb1ca20cda006c0c7048e01bc00e851d0ade168c0dd84a5025e138c27784d903f2009c0068edb0bde06ac14589730de21104262856d0ae6162c2a28bbd06c603c416985ad00a606f44588029116906f60e885ab004221c20ddc12f003a009c006806f0a3a15bc5d082db0966159c2b085a312761be4220832f076904be00e84ab01d731dc5d040e594722e82063c51d18a208c400e8b9b018e1474118856f000a24ea069c94d18fd031e28e8231004e15bc2e18005142d01be1cc851d0ade16542d1865b01a601bc28e83990d0a009c0728c9d1742031c51c856707160e4c259884b045903963f5806f0b2a15bc32d86851db6009c28e81bd03763094063848309de20f429a8e89025e076421540c78fd60e6428e856f0b2a168c4cb865b018e10ac1ac85031969031e147818301c901be1cc851d0ade16542d18997004e1a1432d8edb16aa13bc1008347071206ac075806f050a081400685db018e11cc5d0824f036206f42528c3d07a231041c683f907e62ea410e438d8b5616b443887d512b60ef449b4347873214742b785950b46265c32d80e581ca0a32075c5950ade196c01382010a3a0db43428b55081213bc1cc85a3132e0e2403782850b1610ac2b380eb0bda0d1c09240d381a631421c4c8c50bde063215ec01d18dd05fe15e817e834f145401381a686c70e1c406434b8e6a26841a542658b5209921a5c5ad13bd0d1e2b783f4845b08b450a406d80da177213dc06d04f5002e036800a862301b418842df80da0b7a052c06d01490cf603685cc864301b4724431f80da1752154c9330ff607ec45d42a3804e13c2143c7370fca277a121c2b7036e090c2a4854b09422d4c2eb427d914a225c1f68880845728e411540e791ea2614073807712f5039e4c284ed01ce20ec3618e37113e09f40d887d710bd09f64c284ed01ce000c42f801d0f821344600894481cf26141fb83f907e225144bb89611c5e039c013897a842f159c1c589e2836b0a8c15484d6833305bc32b8a84827f391c0ff821681d30d7468040b988723b3c059cc0901070ddc3a1407581222bca039c53b155501c6423879301021f7a036c07300e201b2039c02700da16a42d6875480e301dc2d4876080df105c05c406d80da06d43ae406d80de01b43b8831f1bda1ab4355863f01d202cc38787390b2e00da037c31f067a01b43b88ded0d5a186c74785190df901b638385d901061bf4039859300da1bac18f807100ea01bc2d18749086a1d140cc873880e701bc03985710ade1c1c39c875d01661864324408380da1bac18f806f00e603ec2898739016618f4074870f0412020c3a4828713f61c1c09f870d01e62892041c6eb00e201d403787451b321a242fc808281d301c4039827c816701b4375807100de17dc041ce070e0d01b6041831f068e1dc438c85530e0e10e40368ba502f21c3c19080e901e202cc66480c282f3144c1048178868f1c1c041831f087206d43ae8ded0d5a18fc36d870f0b2e0a2c14487570aae13e20dac027063d020e04187710dfa1c1c18f81b5067b009c3ae41b580de01cc30240838dfa0c7c041875d087206d4038807310b21c1c0e08aa31532298c142870e8643396c36d431f8eee) (q (ReplayFast.packedGroup 6 0x644ee853d13c20d544e2823d077604844db813f135501562b78571005e1c24645856f0b3a07ac4dd402f801615bc2b8802f06ce015402d8afd16220a6c02f846080b7016c0054055805e002c2b8805515fa0f2423a840880ab00bc0398301001601541b98063166201b474b84c901dd01b6005802f00e601541b9806306022cc429e8b35047a0dd4194856f164e0a4c278800b06ce12dc29584f709be2baa031c5710792102202ac073019e0c04005802f06ce01542a7805b16620294549853d07760f4c59a8a55047a05bc031846908b211441f08b2706a22974188806d14ea036403ec14b0285018e2b7857101ed016e1b3859f0aaa2f3c1e4847504a900be039800b0ade15c401782c7019a00cc4f7847500f900ce039856f0ae20b1c066806300162bc458684750a7a2a2c2048b1707760f3411e8355149e0c4406d821e805f01cc2cf856f0ae21674153802f010a0bd457a803303da2aba019c2f515ea0dd401980cd001615bc2b881e700b607042e58acd12e603a410c809d08be0a741c78a8d02d611b4502405b95ea079c02d8acc810b01cc06680630ae215bc2ce859f054e002c5788b0d08ea0dd4067853d08122c5c1dd83cd047a0d545278a5d14de03a40f681e715562b2402dc245037500be0178af503da06ac557402f86e601cc17d802f160a07b40d58aba805f15c42b78511005e002c1ae84f3066a15c420483bb0652102c02d8af903da06ac558405b8ade0d3414a867b03fa1952017c3290016167c2a7855515fa0d741b983350686033c5938a0d005e09541ef8c690816097c44c867b02960212005c59f0ade153c2b8855500b601cc087800b012a0f6406682c7066a0dcc2118178819b081c17f82f916190256005859f08f20252052c56f0ae20b1c03981710199025604a800b00e6016c05280cd028e05840b8c5e501dd058604a805b00e6002c05280cd06b605842b782dc828f01cc2a785710aaa0bfc0d7820b028e0f720b0c073019a153c2aa82e905d60f7426480ef05fe082c0a3c117145503be0f38ad4819b06140c140a5812a016c2b785711bd60a6c02fc5df00bd028e55a820b14390256005807300b615bc2b88afd05f20c0c0f08af5160a0b1c14d8bfb154e0dcc09781d68017043c2cf856f0a9e155c2b8855500160b1c288833506860dcc21183230812048408d8deb05361b1c1dd8169157204bc00a84e9028e02545438af9144e292c35e8a6a812b15c42b7800b0aaa153c163837306460a6c2ef8deb00b6017e0f981ed03c6132455d400b821e016c005809500be01cc1808a97150e0bd4546856f09e21324051405f80e60c0417a859d014a03342a08b2103ce07b456e805f1575033629e807305ea0c041b980a502e20dc41bb846900aa0334591823d06ae04840f6806d145a2abc0a58153064e2812066c56f00e615c44f7856f0426007a052c171019a11a402a8b0515ea14f4584835701de029430081f081df2c2463e8241158a2b8c26481de812b01cc02d810f00160c042b785710812046c1dd812101de025407bc07d13dd03be02a8a87152e28f450c80cf0a7a05dc0778a9b156608f41ab8320812b15c409085550a9e0c8c039805b021e002c180859f0b3a0254513816103da079c50e81c7144102562aa854f0ae20c8c08d807300b6043c00583010ade02545258a5b03ce13c42648a44812b0ca42b88409077615542a7832300e6016c087800b0602167c2ce80db150a178455985c70e0a025450889ff0692079c3cd89f6812b016c066810f0ade0ce407b8b0515f214f4278834f0992025463e8ac481ef043c0b8805b019a01542b781e703da087455d80f703c508762b7889b053a2b04568834f0831002e2b7857115e22a2c005832906e6102408d83bb0242293c5158a850bc2171c38281ed03ce280c555829d1591002e545817115e2033c2a785710aaa002c1918409023629a41dd8121149e03545158a0308de07ba005c00b06e2087210fc12114550876578856f03da2aac109c1c3080a0ba2005ca8b02e22bc4039805500c62c3429e8353162e002c559811b149e0f0c09080ef1455043e02d810f14ae084c08d8b2e842701cc02d857105fe0be41818b13163e2cdc1ad8bfb1722078a087c0730ade153c2b885550212043c59783dd05fe084c0d7410f843e2cdc0848b010ade079c2788ad909922c7c087821c843f07cc580420b8ae2082a018c3e9006108762b7857100e6102417a821386e60b1c58941bd85fe01ca02dc59f0a9e15c42aa821300b627541ee8479035d016e4ec8213037a26bc2b88409043a27341e1805a843b15c420483730ade0b1c4e4845b06e201cc1f282d305de276c55c8575016208742c841bd842627640de810e843b1b2c18441bd877626bc0bb8057138a04844db89ab01de2acc0de853d13c20d5c00541bd8b3a15044ee821d099606f44df421d93ba15bc269405b939a0d4c02d89c50ade15c41b98073058e26dc00c89c902e22774148853d13c2002c0fecb3903fa0b82109c59f0ae2046c08b89d508f226ac105c031077606ba104c117135507f625b84f083e305c453841e383c607c44dd81e7153d07c60f6822683c7271455381e3158906ee2b7859d033a06ea0f5c235027907a617e830113a907864e282ff15e107660f08a2083af01cc2b88165127d013e1ad859f0b3a) (ReplayFast.packedGroup 6 0xf9405d82c718da1b4418983830596012c73c80890402378c0a1801f065a2ae40a682108177354c26480c71a81019e1dd81b700e613ac15984950382032c5d580bb00ce048408d8c931a2e335c1fd81530331032e24a8329058e06dc03984eb0566128c34b86651c5e000c05b87a30bce1f9a064cdeb09e2354a063c1e71a5902ee05d8baa817b06e413540bb9a960be46a74093870e1234049400b80160932058c00b0ead02a60058718814b002c3a440a380161c0a007c00b001d0276005888a812b002c42c409380161962047c00b0ca50216005861e80fb002c630407780160aba03ac00b1e5901b60058a6680d3002c2d140638016163a030c2c10125017e005811107ae077202dc4bb18aa0c5427381be80ab002c5a84003808e01cc0138055003a000c058865d02ba140202bc4310031000e0238005008e015c277800305b6015400e81b100e6009c0b284d900d216443618e370b5a1cdc3eb815d0f39000e0398047004e01540b2805709de007426c80690b221b0c33582ad00b6011c1e3800280b70064085876480af011c001800b1552172428a8335067e3cb462d4003808e0154001805700a20b240028e4680af011c0018aa9000a391c0318047155214f402386fb0006001402b8bf91c8e321c0058047000601540028895008601cc013801d18562cec28a80ff1d7e3cb420d8b5c80af011c07c8aa880ab011c28a805500ae13bc02d848500c2391c255805f00da3cdc34f889503420ae42478b1b0806162a036c4ab1c8e320c031c53d030e1bea02fc04700b6015c2778055090a01847238c87095606c426a84d9003a145401380730e2e282c5a1858b00be1c4c0ca83e506f616443618e370aa203e444d8bb10616018c2d687370fae1e72031c019082a049c1c7405f801607fc72384850b7a164c28a8f37172622541d2839516fd016e023805500ae13bc26a84d9003a1454013806d00b60afc46a800901e218845d88b7507ca02a42c8405b80ae011c02a801d0a2a009c03980030022391c255805f0032016c1f283f907e2085439b8e6f0a8a03c40cf81a10cee277c2d4814f0f8d016e023802700aa000c02d80ff1be5016e023802700ae136427784d5000606c41a58289008e009c02b84d909de135400181b106960a2c005804700aa007400181ff0a2a017c036805713fa30ac33484ab1c8e0044031805b0ad606841308b9312ba3cb2036c00b008e015402b84ef003a14540138073014e02b405583750b6a0eb406b80031c8e07fc2558df30cd2017c0a1806300b615ac5c98b5c80c7157c02d405f801610bc79680bc80af011c02a801d0a2a009c4e78057090600f464e8bf9168e0314058801103fe2fd444a819d034e20b408280dd0a6e14d4658837901562dac5bc805b828602ea02bc0470a2a24f402a8073047e00440ff805715a60a7c02d89fd0ace129c66382970dbe0b5202dc0470a2a015402b829f004e2a244744057890a0a6454480a080ab0014023c04706e60c72023c16700ee0aec2d48046809f002c21c87190a3e01d4329809119d61d240478ce7038a08d2023c04700ee002c38c899b087214643a4800f0c3e006407180c106e60754070892c808f002c023807700e601542d4899b0a321d2400c8373003e24b437881b1061a013c01b89cb1ca627f202ac00b008e01dc03980fb100e10dc16181b10b52013e3e58951125a0fdc1de404780ee17a2020c4d9050500ce1f280b880630acc039402f80163682016c4eb00e5006600c802d005e25e444e8c5d00e602dc1b9891a805b0064016402f80322172016c02718b900662d480e68017002c08e802f00e600641f28de9023228e40168033154e27cc0518a41143a29f406584690062054c0c440338016167451c802f046a00642b7805d018e075a00cc00b01ae282c005859f0ade167451c8df1046a01040918019156a28345498169019100660058123003100be35a800a80330474517400b808e002c00c8073005e0bfc1b98032808f0064039802f05fe15bc2b8800b06e60b1c0f08303009e079c0f68ac9038e2aaa005c54f00320f942b881af0aaa002c039802f05f2015c1ef820b0ade1eac395830305fe016c1638a691456035464087f1008e015202dc01900e600bc181854f07ca15c40d7855500160be402b83df009e0d7410582ff00b628ac5138bfb17220764051405b803201cc01783030a9e0f942b881af0aaa002c17c805707be013c17f853d0a9e0f942b881af0aaa0f7c1dd820b0ade1eac3958c810fe2011c0cd88eb149e2c5c11e805515160ce4048805b161d015e1058571035e0f4c08b8a2c805f006401789af00ae0dcc105820880af00bc4d7801900e6002c2b78571058e272417889ef139a29e411983d315720432017c01907ca01cc005856f0a9e15c42ce8109005e272417881e9139a277429e80571d5a06bc2f28af706e604344f74057938a01cc00c83e5021200bc4e481e913ba14f44f0823d00ae002c1ae854f0776017c234845908a20dcc4db83e101a205bc4e883510622297413d80d900fa26ca02fc01900e6042401789c90ade15c43d582b50ec9016e083835101b20c4202ac56f0b3a2dea023c59d008e2ba2017c01907ca15bc2a785710aaa0b1c1b981af04160f7c09d89aa803300bc4ea800b0ae2016c4e6807300aa11d420483cd135e))) (q (q (ReplayFast.packedGroup 6 0x38a2023c4651da6118a021cef716cd00e616c80728053096412b80c6802f2f2443d84a10ce615245dd400d802e0dcc00b800f1db614641b883770662091c53d8029001a3222014c519002e003c01480a50002164c03b80430546049455c8c05030d00a628c8017014a0064007800100e600140118edb16aa0dcc5e2837106ee0114163824901860a2c0a284df00522d24297805309ba326200bc0050a32005c023808f0072170c47480d513520b342e58b0300d500e600b8047011e03fc1008001000a011402a801900e6008c76d84d909e200e401b8083051900e679386970cca19c464d803b0dba03ba00bc001000a005c02280230a3200e401b847f00922d542e188e90a4207e406a84fb02722e82024c53d000a13c400b80010a320b1c0218045138601a42208049066224a419b8c550fd610ac2ae8391042d01260008005002e011401c82c70a3203541188ba1059a096c581846708d500e600b80ff0402001476d8049007213c455c8e510b6500e628c8e5111d1005e01c8001000a04bc00b8c77171100e60218073000a008c01c82b500021d92021c0050a32010c07240398a32270c0348345174200145c4804d0a3208c44e180690862008c76d837506de07e400c8c55028a1d0c26f804f08ce0a0422380b080031a1402884350daa025403e80370002006428c82191cea030401c8a3914c227044dc89cb047601641878e7b026e0c7a028c68500ce3b6c00285190286051c03e828b016e08ac04980d517420b345c481c30b962c0c0288545022a0cbc0924093800a146434280670286051c03e822b016e235401b861305120a2c2cb8edb06f224a453488e906620d7c278820502960cbc0a680930aba159c480414d875e31b46744093989623dc049414b8706100c5ac41478032030472884f306f228ec3808e75165a28e427a414380ce3b6c0028095135a01244cb815a800716ac001413f8b56033205bc8d5000a008c077873700e602dc17340038006261a011c003004504ee0018bb280df000c037413380060aa2038c00300e1049e0018636823f000c1b5411b800609f208cc003055501ee001807a813f000c04f410f80060f02086c003032d014e00180528217000c43e41098006332a083c00310dd04160018a0e8207000c44b40fb8006230207bc003122d03be001892481d7000c41940e9800620ba073c003111d038e001880281c3000c41440df80061bfa06dc003126d036600188d281af000c4b840cf8006264a066c0031169032e001895a8193000c3f640c7800621d205dc00310e102e600187e68163000c3ea40a980062022048c0030f4500de22680030122146430580a9119e02c400c800f0fa204ac0a78037076d02c60488519014a1132048c44d0006182c4128091004606e405488cf101e18a434a83731266104c039409180060244013898e8153000c048898f004e000c011860b0122263c2cb809d126601cc00180b71161024600185ab134902361c28018808728e40218a12811310dc03a408783fe156c244836909d101fe641801880cf011c5ca406583a6006202ec2b100e5013e14381b70e6d011e00785970b2616642ca859b0032011c635822f01821fac27981d502c6047427a40478b3616542c98597001e052c0608e4f01c613cc048822903aa011c4d88137138226e44e989cb1cf6072402c8ec31485011e2cd8adf1bd1003e3678005009e003c022c04708b5003e00286cf009e0b1c00786431472270a011c2bb008a008c367894e80470aec02284390046232c432808700ba006412c837f00ca3884093809502c631ec04640658576011402e8439088605245c0404590ca008c46587c9008a253c03280190256019a032c2bb00ca0f544b440658f922194022894f01e6008c4658a4d0c5619c41108072808b008c46587c900fe00640958065103a0aec2038949039a1d7c1b9837700e624ac2da80811842011415682ff115e2cfc0818df0808b020420384350bea30740788a53008a327a03fc2bb080e008c58d8861066a30fa032c2bb086a008c4658865023e327c0788763025600642ca8088806f10d401b811f07fd008e032802310c901765f680550b2a01fc02e88ca811b03c40d44049809201f203fc865010e20744548cdb0c5619c403f405d8872025404e805c810f01540548439016239d4101808d010e33ec3788df1139501764cc82771ca220740fd850f024e219402e8a9880cb165c15d800f0f92165c05c894f0576019403e88a9085a219400c837f08b6057a05cc59701131b5415d40239152095c4ce858105120a2c2cb82770ebe1d6c40e85ab05760274011892b19b618a4311862b0c2e386c31785f70ce238a4139827100a6073c03f87c9010206b4112825103f213fc4cc8089129e33044a44089810216fc703816f01be063c2ff85fd0bf62acc2f5833d02e604cc2278b7280ff165c04e892b0d9e253c0398ca112d2101405c406781e61d8a02ac51900a9019628f843700d1012e28b8068803f06dc03984eb0566128c34b86650c9e125400f83bb036e01cc27582b309461a6430483290096019c0328123023a046451c80d703ee324c1ed8cd71a2e30c4494816f01a211a40f7406780e613ac0db82b30096354c033853f00fe08d2025c329092a391416380671c5e03aa00fc32900e60b4c0648307060a) (ReplayFast.packedGroup 6 0xbc6c9400789a6000c0008053004611f409e849d0d3218b4347867d038213c400385170a1a00dc009810f09c203a2009c003000a060407780d50a4600e4523400780a6000c002872505ae356403780390fae040a001c013008a000c00d80291ca2003437a8c910c463a040038037003a008c019805315720cdc04a4007803600a400385ab05420362003c2e701ea277a001c045001a000c07881211676004c37a8765000e2edc3ed80490366308c61b824308e2008c0c68c9d03b601ec6164013808a1972001c0450e82000c003c00d008a197428b800700ae01d4033862b0ce2188c740862f005211ac3b286f50366004c1ce83a1084a151c15681510046005c5fc80370086014c29281070a46149c1118c3b019a094452e81a28027011442a808f13be2e3c07a803a800f011432e8765001a034c02c80128007000c025800d008a19740248007007e30ac08c80d30042072c0c54003808a1d040068003008a003437a87650fb601240038f11013602646158015015a083c02e873a809701143a040498dea11ac04087da808b0dcc0248027001a070409e80230016011450f80a3005a14fc64b40458092048421c8027001a070409e811d008a0b1c4da8d4f175601b40498d5280930dcc013800d038204f4011800b008a0b1c6498bb7023a04846188bab1a9e049c038809302a9010e01b86290d4613ec37a810503f6064a01dc27900a6300c01b401f80a2025200bc0770df61214285824900ae12cc1a48ebf00360c5a007ca6d0031000e00d8003001e145c044400f8006009c0118049000a002c00780170bc600ec06d804304ae0dfc2c086290c461a542dc882b08fe014c00f8036802f002c0138023000a005c12180e2802f002c01180050372012c12b80e7056e005a025c0230372002c2348005077608e413487810196039c08586290c4618ac2c086170c5e17dc0d6815902ae05b406881290d0209ca001c0030092001406986f508d61f6c66d80c10ccd000e02480050b2e034c02580570006004c3c68059811e33d2009c7590eca0dfc77b8cf502be18a429480588007000c0094059855a05443f8808f014a06f401181b303ea2fe403d40138026032a024c597000a1b943c4877b0cba002c04e800f16ce02dc21f887a803f09fc01e84d9004604f40a884a2801f01440074005800a008c016800d000a07040248e2f000a008c00080410b6e0ab402c86e5003e305a02cc00b004604f425186970d321994316805907f6179c0388bf7012101662f18bf716cd010637a87db008211ac0188790809310ec0248341181d012621d8075087600140118b43097e0ab4078800d06e61bd432e80411eea00a45e640478cba00a478740418cba06e406b402b81720242002c0411dea00ac27780050dea034c029865d19b6188c3178048805701045de8403058a145449e80411ce23bd472f8055008e129c0d3802b0b12257c02c8cb9010501660208ef50a2a24f472f8055008e166c1c18e7107ba0f6402f80a711d100ae0208e71034e04940208ef50a2a24f41628e5f00aa39c402384a70222016463a80630b7a00ac18c8c5a80c703fc29c85a680b3145405788e8808f32745638ad309120ecc2c38b3d1bfe044c0414041804e01640208c0f095a12ac3548403070601d44748201015e045c3a380a1008e0b9202cc515193a0a9408b84031802009c0208e2f0a2a01d40bf83db039a24a401380ab015e011c1958ccc8083045c1d58587075e16842598055087a0014020869f004b009412e8e0b033e1bb42544041875e1684259843d087600140d88055086a03c432e86f50fb611ac13580810c5617dc0ab812b03260362019c0ef0b56022c173402f861a04ca00dc01d0066018c05a8033004602cc020802f001a006c0c8850d00b20214061813f04ae03941858ab90116014a072cacb0d06189c64840b58066008c0598041037200bc006801b12ca06442868765021201641be81a5018607040728d5100a6086c55c404180661972017c00d0066006c02085890916143401784ff157214bc02c8c55036a31d405a8b6c808300cc717800d0036008c029850d005e025402c808506fe0394020806f0b5603be04580cc808300cc717800d00362e5c6098041008a13c46b740e585ce323439b403388720254019402b80560834248850b01bf0d9463a40338046003401981348167035c21c85970146003406f8515012a008c09a83e50165035e00686f4810b02143b240598b2e016403440bf8c462c6205ac0bf015e02d41b040b9817202042f140bd83723bec05e40d5820603dc05480310259019e0148266802702ec07980b0801f019c0a4400b81aa002c013800d004604f4086802d06e6011425186970d321994316811f0fae1e242f38b66801703c421c8163001e3b3c57980d702fa004c04e800b19be3304036824b0971004e0be8e3f002632da06bc43901e22bcc0078373007e337c1b883771d46058c76783a302f601b421340d581e232b445740cf82762592039c07300a5031e1ac8c74818708dc067844501ad030602e8764816f2d9c0138031004501ce2728072814b0bf40394093860601ca047c3f300e5020e205846280fb102c19240198852006203bc31b003101ae22a801880cf114400c40598866006202ac42f003101462168018809f165400c40498b0a)) (q (ReplayFast.packedGroup 5 0xdc09e800e800f000c00084350016009c0118011000e235404a803708fe04f400980b700e2309c5b340078002004401380090702002c0038015157204f4185801704d6188c70d8b69082a02c409580d8802f0e0405d80eb0f1203a42258bd4802b00040088027004600240058037027a004c05d80eb0f12112c0958e190d0619e40168eee8027009c011847f005a02f2008c6cf000500260008003000a00340548003000a094c21a800b004e008c0dc800901f6235404a80f7006e003e018878e8013000c0028253004e008c0dc800b163218a43518435012a00dc1b98ee901ed000606b80070006002446a8001006e2ae41858077001e0e04014865c8003000c000800700122d1c09e802311aa00b40234009800600040048023002200b402040118012000c000813d03820014011843d003602542a181011ca200dc51c8ecb012e3c84570807f002a03b4061877f03ca011a004c00709de14540018001193a001401e82e3003a2fe47888483018a016c0ff81bf151e0374012855d0a6a32bc00480c3034a00ba007c003000a033a004c055001d001e00680090242001c0138003002e002400e80111856145434f8025000a391c176820106da1dac00980648023005c004869f033e001c026801103fe331c001801d1512008407c8060804304840044017800e009c0018005002e00d46084017800e000c00e80050a2a05fc1768009004e014c5db80cf00721bd432e81b3009230ca009c003000a030c0d280168013000c00385150012013c01040098012001c001801300562fa4488402b8026000c0028007004e06940618515001205fc176826f003a3c4400bc0530006001449c801718ca31140e8811a802f000c002809f005600e41364013800600140038027034a030c28a80130282048c4e980688027000c00380270a2a00240bf826f003a0b6c03e85b5002d002600380130006391c255807f001200cc46a853d018e1bea019c0090006001c00984ab00fe391c2528c5b006600ec29e8eb28077067c500402980060014061840f0d06189c0148c908067037c63a81310a1100260018007004e004c255807f1c8e0074004807d1856005a017c049006e31340178c62802f00dc0018005034a030c02484010fb5004e00b80110025005e00380030a2a009c35c85c9053e23a2009c007000614540398017003a0b1435c81ff17ea22540d380250026028414c4013800e01cc009402580ea009402a4013905a000c35c8515127a009c009802180aa01a2009c03700060014009401780061ae428a89cf127a009c00288931eda2aa403f801105c603f40438037002701f406181a51b9a) (ReplayFast.packedGroup 2 0x4003801f000600040028007086a023420383b11002006403c894900d60a2466040058006001c000800500060efc0004005800a101c4a4806b02e9001e00680090702000400380e10afe1b940018435001e032404a80270046002c01b847f027a2d5c05f400f804e008c3728003086a002c46a8095182e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27045 : (runProg 6 (evenMask 217) (s27045,get4 s27045 0) p27045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h88 h94 h96 h100 h104 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have u128 := (R u64 Z3264 64)
  have u95 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u94 94) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1658 u80 80) u88 88) u94 94) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s27045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5271,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1051,(R Z6060 u88 88),Z1051,Z1051⟩,⟨Z2269,Z6888,Z2269,Z2269⟩,Z3472⟩,⟨⟨Z267,(R (R (R Z5452 u91 91) u100 100) u124 124),Z267,Z267⟩,⟨(R u95 Z1484 95),(R Z6298 u80 80),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u57 Z2518 57),Z7065,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨(R u76 Z479 76),(R Z5694 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1834,(R Z6522 u88 88),Z1834,Z1834⟩,⟨Z2758,(R Z7349 u88 88),Z2758,Z2758⟩,(R Z4271 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5833 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2095 57),Z6762,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3031 57),Z7627,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4929⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5305 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1088,Z6118,Z1088,Z1088⟩,⟨Z2336,Z6928,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u7 Z308 7),(R Z5489 u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1695 65),Z6352,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7104,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z5733,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨Z1920,Z6646,Z1920,Z1920⟩,⟨Z2825,(R Z7421 u80 80),Z2825,Z2825⟩,(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5865 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6789 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7714 u88 88),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4962 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1145 7),Z6178,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2396,Z6964,Z2396,Z2396⟩,Z3613⟩,⟨⟨(R u71 Z332 71),(R Z5557 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨Z2634,Z7167,Z2634,Z2634⟩,Z3858⟩,⟨⟨Z646,(R Z5760 u127 127),Z646,Z646⟩,⟨(R u104 Z1962 104),(R Z6716 u80 80),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u120 (R Z2926 u88 88) 120) u128 128),(R Z7514 u88 88),(R (R u120 (R Z2926 u88 88) 120) u128 128),(R (R u120 (R Z2926 u88 88) 120) u128 128)⟩,(R Z4616 u124 124)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5980,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2198,Z6814,Z2198,Z2198⟩,⟨Z3355,Z7827,Z3355,Z3355⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5401 u90 90) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6236 u80 80),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2450 u127 127),Z7020,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3674⟩,⟨⟨(R u65 Z415 65),(R Z5666 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1791,Z6448,Z1791,Z1791⟩,⟨Z2674,(R Z7241 u88 88),Z2674,Z2674⟩,Z4082⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5795 u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u71 Z2016 71),Z6740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2958 121),(R Z7581 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4691 u127 127)⟩,⟨⟨(R u20 Z971 20),Z6026,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2240,Z6860,Z2240,Z2240⟩,Z3424,(R (R Z5207 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5283 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1058,Z6078,Z1058,Z1058⟩,⟨(R (R Z2289 u100 100) u124 124),Z6894,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3515⟩,⟨⟨Z288,(R (R Z5463 u91 91) u127 127),Z288,Z288⟩,⟨(R u96 (R u95 Z1581 95) 96),(R (R Z6308 u80 80) u88 88),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨(R u121 Z2542 121),(R Z7075 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3741⟩,⟨⟨Z493,(R (R Z5701 u100 100) u127 127),Z493,Z493⟩,⟨(R Z1843 u40 40),(R Z6530 u88 88),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2769,Z7377,Z2769,Z2769⟩,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R Z780 u12 12),(R Z5842 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u121 Z2119 121),(R Z6768 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7641 u88 88),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5312 u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z6128 u88 88),Z1108,Z1108⟩,⟨Z2346,(R Z6939 u80 80),Z2346,Z2346⟩,Z3568⟩,⟨⟨(R u71 Z319 71),(R (R Z5497 u91 91) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1704 65),(R Z6360 u88 88),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2598,(R Z7120 u88 88),Z2598,Z2598⟩,Z3806⟩,⟨⟨Z606,Z5739,Z606,Z606⟩,⟨Z1924,Z6660,Z1924,Z1924⟩,⟨Z2839,(R Z7484 u80 80),Z2839,Z2839⟩,Z4531⟩,⟨⟨(R u65 Z853 65),Z5956,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2173,(R Z6795 u88 88),Z2173,Z2173⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7727 u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩,(R Z4994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5372 u90 90) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),Z6188,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2407,Z6976,Z2407,Z2407⟩,Z3647⟩,⟨⟨(R u7 Z336 7),(R Z5571 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1760 u100 100),Z6418,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,Z7184,Z2649,Z2649⟩,Z3862⟩,⟨⟨Z651,Z5770,Z651,Z651⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,⟨(R u57 Z2946 57),(R Z7520 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4650⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5998,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2220,(R Z6818 u88 88),Z2220,Z2220⟩,⟨Z3375,Z7831,Z3375,Z3375⟩,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5410 u90 90) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6248,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R u65 Z424 65),(R Z5673 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1813 u100 100),Z6472,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2681 20),Z7275,(R u20 Z2681 20),(R u20 Z2681 20)⟩,(R Z4114 u124 124)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5805 u124 124),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u71 Z2022 71),Z6745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7605,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4704 u124 124)⟩,⟨⟨(R u20 Z977 20),Z6034,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2244,Z6865,Z2244,Z2244⟩,Z3441,(R (R Z5221 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5290 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1072,Z6094,Z1072,Z1072⟩,⟨(R (R Z2318 u46 46) u61 61),Z6899,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3525⟩,⟨⟨Z293,(R (R Z5472 u91 91) u127 127),Z293,Z293⟩,⟨(R u1 Z1663 1),(R Z6328 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),(R Z7084 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩,⟨⟨(R u76 Z523 76),Z5710,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1893,Z6614,Z1893,Z1893⟩,⟨(R u126 Z2806 126),Z7393,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4416 u124 124)⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5849 u127 127),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R u121 Z2126 121),Z6776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3095 u28 28) u58 58),Z7683,(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6156,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u126 Z2382 126),Z6951,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3574⟩,⟨⟨(R u71 Z324 71),(R (R Z5504 u91 91) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1723,Z6378,Z1723,Z1723⟩,⟨Z2608,Z7145,Z2608,Z2608⟩,Z3824⟩,⟨⟨Z621,(R Z5746 u127 127),Z621,Z621⟩,⟨(R (R Z1949 u46 46) u54 54),Z6694,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 Z2854 120),Z7495,(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z4554⟩,⟨⟨Z864,Z5964,Z864,Z864⟩,⟨Z2183,Z6802,Z2183,Z2183⟩,⟨Z3319,Z7801,Z3319,Z3319⟩,(R (R Z5000 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5377 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1194 20),Z6206,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2428,(R Z6984 u88 88),Z2428,Z2428⟩,Z3661⟩,⟨⟨(R u7 Z342 7),(R Z5583 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1764 u100 100),Z6426,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2662,(R Z7200 u80 80),Z2662,Z2662⟩,Z3868⟩,⟨⟨Z657,(R Z5778 u127 127),Z657,Z657⟩,⟨(R u7 Z1993 7),Z6729,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z7543,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4668 u124 124)⟩,⟨⟨(R u20 Z926 20),Z6006,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2232,(R Z6831 u88 88),Z2232,Z2232⟩,Z3385,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6266,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u64 Z2473 64),Z7050,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3713⟩,⟨⟨Z440,(R (R Z5679 u100 100) u127 127),Z440,Z440⟩,⟨Z1820,(R Z6502 u88 88),Z1820,Z1820⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),(R Z7299 u80 80),(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z714 7),(R (R Z5816 u124 124) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6749 u80 80),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7611,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4715 u124 124)⟩,⟨⟨(R u20 Z986 20),(R Z6044 u80 80),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2250,Z6870,Z2250,Z2250⟩,Z3451,(R Z5248 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5296 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z6110 u80 80),Z1076,Z1076⟩,⟨Z2325,Z6918,Z2325,Z2325⟩,Z3533⟩,⟨⟨Z297,(R (R Z5480 u91 91) u127 127),Z297,Z297⟩,⟨(R u1 Z1675 1),(R Z6344 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2576,(R Z7096 u88 88),Z2576,Z2576⟩,Z3783⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z5724 u127 127),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨Z1902,Z6628,Z1902,Z1902⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7404 u80 80),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z4490 u100 100)⟩,⟨⟨(R u1 Z825 1),(R Z5858 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2151,(R (R Z6782 u80 80) u88 88),Z2151,Z2151⟩,⟨(R u126 Z3197 126),(R Z7708 u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5353 u90 90) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),Z6168,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u126 Z2390 126),Z6957,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨(R u71 Z328 71),(R (R Z5531 u100 100) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1743,Z6392,Z1743,Z1743⟩,⟨Z2619,Z7154,Z2619,Z2619⟩,Z3837⟩,⟨⟨Z632,Z5754,Z632,Z632⟩,⟨(R u104 Z1954 104),Z6708,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2877 u127 127),Z7505,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R Z4583 u124 124)⟩,⟨⟨Z882,(R Z5972 u80 80),Z882,Z882⟩,⟨Z2188,(R Z6807 u88 88),Z2188,Z2188⟩,⟨Z3323,Z7814,Z3323,Z3323⟩,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5388 u90 90) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1242 57),Z6224,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2434,(R Z6990 u88 88),Z2434,Z2434⟩,Z3668⟩,⟨⟨Z387,(R (R Z5661 u100 100) u124 124),Z387,Z387⟩,⟨Z1773,Z6438,Z1773,Z1773⟩,⟨Z2666,Z7219,Z2666,Z2666⟩,Z3899⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5785 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6733 u80 80),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2954 121),Z7550,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4679⟩,⟨⟨(R Z966 u84 84),Z6018,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2236,(R Z6837 u88 88),Z2236,Z2236⟩,Z3412,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5443 u91 91) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6288,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7057 u88 88),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3727⟩,⟨⟨(R u76 Z467 76),(R Z5689 u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1827,(R Z6510 u88 88),Z1827,Z1827⟩,⟨(R (R Z2740 u54 54) u61 61),Z7316,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4231⟩,⟨⟨(R u71 Z742 71),(R Z5826 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6757,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R u57 Z3021 57),Z7616,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨Z1023,Z6052,Z1023,Z1023⟩,⟨Z2259,Z6881,Z2259,Z2259⟩,Z3458,Z5261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5275 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,Z6070,Z1053,Z1053⟩,⟨(R u76 Z2272 76),Z6889,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3473⟩,⟨⟨Z268,(R (R (R Z5453 u91 91) u100 100) u127 127),Z268,Z268⟩,⟨(R u95 Z1485 95),(R Z6300 u80 80),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2535 121),(R Z7068 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨(R u76 Z481 76),(R (R Z5696 u100 100) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1838,(R Z6524 u88 88),Z1838,Z1838⟩,⟨Z2761,(R Z7350 u88 88),Z2761,Z2761⟩,(R Z4291 u90 90)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5834 u127 127),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u121 Z2112 121),(R Z6764 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3032 57),Z7628,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4931⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5306 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z6120,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2342,(R Z6932 u80 80),Z2342,Z2342⟩,Z3563⟩,⟨⟨(R u7 Z316 7),(R Z5490 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u65 Z1698 65),Z6354,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7105,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z5734,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨Z1921,Z6650,Z1921,Z1921⟩,⟨Z2836,(R (R Z7436 u80 80) u88 88),Z2836,Z2836⟩,(R (R Z4512 u100 100) u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5868 u124 124) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2164,(R Z6791 u80 80),Z2164,Z2164⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7715 u88 88),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4964 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1148 7),Z6180,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,Z6967,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u71 Z333 71),Z5561,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1757,Z6404,Z1757,Z1757⟩,⟨Z2635,Z7168,Z2635,Z2635⟩,Z3859⟩,⟨⟨Z647,(R Z5766 u124 124),Z647,Z647⟩,⟨(R u104 Z1963 104),Z6717,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z2940 57),(R Z7515 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4642 u124 124)⟩,⟨⟨(R Z913 u84 84),Z5984,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2207,Z6815,Z2207,Z2207⟩,⟨Z3359,Z7828,Z3359,Z3359⟩,Z5037⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5402 u90 90) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1296,Z6238,Z1296,Z1296⟩,⟨(R Z2451 u127 127),Z7024,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3675⟩,⟨⟨(R u65 Z418 65),(R Z5668 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1802,(R Z6450 u88 88),Z1802,Z1802⟩,⟨(R u20 Z2675 20),(R Z7245 u88 88),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z4086⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5796,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u71 Z2018 71),Z6741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z7582 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4692 u127 127)⟩,⟨⟨(R u20 Z973 20),Z6028,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2241,Z6861,Z2241,Z2241⟩,Z3425,(R (R Z5210 u91 91) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5284 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1060,Z6080,Z1060,Z1060⟩,⟨Z2295,Z6895,Z2295,Z2295⟩,Z3517⟩,⟨⟨Z289,(R Z5466 u91 91),Z289,Z289⟩,⟨(R u96 (R u95 Z1582 95) 96),(R Z6318 u80 80),(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨(R u121 Z2544 121),(R Z7078 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨(R Z514 u12 12),(R (R Z5703 u100 100) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1871,(R Z6532 u88 88),Z1871,Z1871⟩,⟨Z2770,Z7379,Z2770,Z2770⟩,(R Z4356 u91 91)⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5845 u124 124),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨(R u121 Z2121 121),Z6772,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3069 u91 91) u124 124) u127 127),Z7661,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R (R Z3069 u91 91) u124 124) u127 127)⟩,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5322 u90 90) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z6138,Z1121,Z1121⟩,⟨Z2347,(R Z6942 u80 80),Z2347,Z2347⟩,Z3569⟩,⟨⟨(R u71 Z320 71),(R (R Z5498 u91 91) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1706,Z6370,Z1706,Z1706⟩,⟨Z2602,(R Z7121 u88 88),Z2602,Z2602⟩,Z3808⟩,⟨⟨Z609,(R Z5741 u124 124),Z609,Z609⟩,⟨Z1931,Z6664,Z1931,Z1931⟩,⟨(R Z2848 u56 56),(R Z7490 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4539⟩,⟨⟨(R u65 Z854 65),Z5958,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2175,Z6798,Z2175,Z2175⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z7728 u88 88),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩,(R Z4996 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5373 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z6190 u88 88),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2413,Z6978,Z2413,Z2413⟩,Z3653⟩,⟨⟨(R u7 Z337 7),(R Z5575 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1761 u100 100),Z6420,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z7186,Z2658,Z2658⟩,Z3863⟩,⟨⟨Z652,(R Z5772 u124 124),Z652,Z652⟩,⟨Z1977,Z6724,Z1977,Z1977⟩,⟨(R u57 Z2947 57),Z7539,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4654⟩,⟨⟨Z917,Z6000,Z917,Z917⟩,⟨Z2221,Z6822,Z2221,Z2221⟩,⟨Z3376,Z7838,Z3376,Z3376⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5411 u90 90) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6250 u88 88),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u64 Z2460 64),(R Z7038 u80 80),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3708⟩,⟨⟨(R u65 Z428 65),(R Z5674 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1814 u100 100),Z6478,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2682 20),Z7276,(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4115 u124 124)⟩,⟨⟨Z705,(R Z5806 u127 127),Z705,Z705⟩,⟨(R u71 Z2023 71),Z6746,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7608,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4707 u127 127)⟩,⟨⟨(R u20 Z980 20),Z6038,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2245,Z6866,Z2245,Z2245⟩,Z3443,Z5231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5291 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1073,Z6096,Z1073,Z1073⟩,⟨(R (R Z2319 u46 46) u61 61),Z6900,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3527⟩,⟨⟨Z294,(R Z5474 u91 91),Z294,Z294⟩,⟨(R u1 Z1666 1),(R Z6334 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z7087,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778⟩,⟨⟨(R u76 Z526 76),(R Z5715 u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1894,Z6618,Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R Z7398 u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4470 u100 100)⟩,⟨⟨Z811,(R (R Z5852 u124 124) u127 127),Z811,Z811⟩,⟨(R u121 Z2128 121),Z6777,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7685,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5338 u90 90) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1127 u94 94),Z6160,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u126 Z2384 126),Z6952,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3575⟩,⟨⟨(R u71 Z325 71),(R (R Z5505 u91 91) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1724,Z6380,Z1724,Z1724⟩,⟨Z2611,Z7148,Z2611,Z2611⟩,Z3830⟩,⟨⟨Z625,(R Z5748 u124 124),Z625,Z625⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6696,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u120 Z2855 120),Z7497,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z4556⟩,⟨⟨(R u20 Z875 20),Z5966,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2185,Z6803,Z2185,Z2185⟩,⟨Z3320,Z7802,Z3320,Z3320⟩,(R (R Z5001 u100 100) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5378 u90 90),Z88,Z88⟩,⟨(R (R Z1206 u32 32) u56 56),Z6212,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2429,(R Z6985 u88 88),Z2429,Z2429⟩,Z3663⟩,⟨⟨(R u71 Z361 71),(R (R Z5586 u124 124) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,⟨Z2663,Z7202,Z2663,Z2663⟩,Z3875⟩,⟨⟨Z663,(R Z5781 u124 124),Z663,Z663⟩,⟨(R u7 Z1995 7),Z6730,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7544,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4670 u127 127)⟩,⟨⟨Z928,Z6008,Z928,Z928⟩,⟨Z2233,(R Z6832 u88 88),Z2233,Z2233⟩,Z3386,(R Z5053 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5424 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6272,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u104 Z2482 104),Z7051,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3715⟩,⟨⟨Z459,(R (R Z5685 u100 100) u124 124),Z459,Z459⟩,⟨Z1821,(R Z6504 u88 88),Z1821,Z1821⟩,⟨Z2719,(R Z7300 u80 80),Z2719,Z2719⟩,(R Z4195 u91 91)⟩,⟨⟨(R u7 Z716 7),Z5817,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6750,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3018,Z7612,Z3018,Z3018⟩,(R Z4716 u124 124)⟩,⟨⟨(R u20 Z989 20),Z6046,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2253,Z6878,Z2253,Z2253⟩,Z3454,(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5297 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,(R Z6112 u80 80),Z1077,Z1077⟩,⟨Z2330,Z6919,Z2330,Z2330⟩,Z3534⟩,⟨⟨Z298,(R Z5484 u91 91),Z298,Z298⟩,⟨(R u65 Z1689 65),(R Z6346 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7099,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R Z5730 u124 124),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨Z1905,Z6632,Z1905,Z1905⟩,⟨(R u126 Z2815 126),(R (R Z7412 u80 80) u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4499 u100 100)⟩,⟨⟨(R u1 Z827 1),(R Z5859 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6785 u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3198 126),(R Z7709 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5354 u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),Z6172,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u126 Z2391 126),Z6959,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3593⟩,⟨⟨(R u71 Z329 71),(R Z5540 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1744,Z6394,Z1744,Z1744⟩,⟨Z2620,Z7156,Z2620,Z2620⟩,Z3840⟩,⟨⟨Z635,Z5755,Z635,Z635⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7506,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,(R Z4584 u124 124)⟩,⟨⟨Z897,Z5974,Z897,Z897⟩,⟨Z2189,Z6810,Z2189,Z2189⟩,⟨Z3324,Z7815,Z3324,Z3324⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5389 u90 90) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),Z6226,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2438,Z7009,Z2438,Z2438⟩,Z3670⟩,⟨⟨(R u1 Z389 1),(R (R Z5662 u100 100) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1787,Z6440,Z1787,Z1787⟩,⟨Z2668,Z7220,Z2668,Z2668⟩,Z3931⟩,⟨⟨Z683,(R (R Z5788 u124 124) u127 127),Z683,Z683⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6734,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2955 121),Z7551,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4685 u124 124)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z6020,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2237,Z6856,Z2237,Z2237⟩,Z3413,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5444 u91 91) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z6292,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2507,Z7060,Z2507,Z2507⟩,Z3729⟩,⟨⟨(R u76 Z470 76),(R (R Z5691 u100 100) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1828,(R Z6512 u88 88),Z1828,Z1828⟩,⟨(R (R Z2741 u54 54) u61 61),Z7325,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4239⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5827 u127 127),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z2083,Z6758,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7617,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4921 u90 90)⟩,⟨⟨Z1032,Z6054,Z1032,Z1032⟩,⟨(R Z2264 u12 12),Z6884,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3469,(R Z5266 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5276 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1054,Z6074,Z1054,Z1054⟩,⟨(R u76 Z2275 76),(R Z6890 u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3503⟩,⟨⟨Z269,(R Z5457 u91 91),Z269,Z269⟩,⟨(R u95 Z1487 95),(R Z6304 u80 80),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2538 121),(R Z7069 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩,⟨⟨Z484,(R (R Z5697 u100 100) u127 127),Z484,Z484⟩,⟨(R Z1839 u40 40),(R Z6526 u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2766,Z7370,Z2766,Z2766⟩,(R Z4299 u90 90)⟩,⟨⟨Z773,(R (R Z5837 u124 124) u127 127),Z773,Z773⟩,⟨(R u121 Z2115 121),Z6765,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z7636 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5308 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6122,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2344,(R Z6933 u80 80),Z2344,Z2344⟩,Z3564⟩,⟨⟨(R u7 Z317 7),(R (R Z5492 u91 91) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1701 65),Z6356,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2590,Z7106,Z2590,Z2590⟩,Z3803⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5736 u124 124),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1922,Z6652,Z1922,Z1922⟩,⟨Z2837,(R (R Z7437 u80 80) u88 88),Z2837,Z2837⟩,Z4514⟩,⟨⟨(R u65 Z849 65),(R (R Z5871 u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2166,Z6793,Z2166,Z2166⟩,⟨(R u64 Z3219 64),(R Z7717 u88 88),(R u64 Z3219 64),(R u64 Z3219 64)⟩,(R (R Z4965 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5363 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z6182,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2402,Z6968,Z2402,Z2402⟩,Z3644⟩,⟨⟨Z334,(R Z5565 u127 127),Z334,Z334⟩,⟨Z1758,(R Z6406 u88 88),Z1758,Z1758⟩,⟨Z2645,Z7180,Z2645,Z2645⟩,Z3860⟩,⟨⟨Z649,(R Z5767 u127 127),Z649,Z649⟩,⟨(R u104 Z1965 104),Z6718,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2941 57),(R Z7516 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4643 u124 124)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5986 u88 88),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2210,Z6816,Z2210,Z2210⟩,⟨Z3372,Z7829,Z3372,Z3372⟩,(R Z5040 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z5406 u90 90) u124 124),Z141,Z141⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6240,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2452 u127 127),Z7031,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3677⟩,⟨⟨(R u65 Z421 65),(R (R Z5670 u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1805,(R Z6452 u88 88),Z1805,Z1805⟩,⟨(R u20 Z2676 20),Z7266,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z4094⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5800 u124 124),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u71 Z2019 71),Z6742,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z7584 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4702 u124 124)⟩,⟨⟨(R u20 Z974 20),Z6030,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2242,Z6862,Z2242,Z2242⟩,Z3427,(R Z5218 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5287,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1067,Z6086,Z1067,Z1067⟩,⟨Z2310,Z6897,Z2310,Z2310⟩,Z3519⟩,⟨⟨Z290,(R Z5468 u91 91),Z290,Z290⟩,⟨(R (R u95 (R Z1605 u91 91) 95) u127 127),(R Z6322 u80 80),(R (R u95 (R Z1605 u91 91) 95) u127 127),(R (R u95 (R Z1605 u91 91) 95) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7079 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3763⟩,⟨⟨(R Z515 u12 12),(R (R Z5704 u100 100) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1879,Z6602,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7381,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R Z782 u32 32),(R Z5846 u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u121 Z2123 121),Z6773,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3077 64),Z7667,(R u64 Z3077 64),(R u64 Z3077 64)⟩,(R Z4943 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z5323 u90 90) u91 91),Z35,Z35⟩,⟨(R (R Z1123 u88 88) u94 94),Z6142,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u126 Z2377 126),Z6946,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨(R u71 Z321 71),(R (R Z5501 u91 91) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1712,Z6372,Z1712,Z1712⟩,⟨Z2605,(R Z7124 u88 88),Z2605,Z2605⟩,Z3809⟩,⟨⟨Z615,(R Z5742 u127 127),Z615,Z615⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6672,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R Z2849 u56 56),Z7493,(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R Z4548 u124 124)⟩,⟨⟨(R u65 Z856 65),Z5960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2177,Z6799,Z2177,Z2177⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7799,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5375 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R Z6192 u88 88),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2417,Z6979,Z2417,Z2417⟩,Z3656⟩,⟨⟨(R u7 Z339 7),(R Z5579 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1762 u100 100),Z6422,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2660,(R Z7194 u80 80),Z2660,Z2660⟩,Z3864⟩,⟨⟨Z653,(R Z5773 u127 127),Z653,Z653⟩,⟨(R u7 Z1990 7),Z6725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7540,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4666 u124 124)⟩,⟨⟨(R u20 Z919 20),Z6002,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2222,Z6823,Z2222,Z2222⟩,⟨Z3382,Z7840,Z3382,Z3382⟩,(R Z5049 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5413 u90 90) u124 124),Z194,Z194⟩,⟨Z1355,(R Z6252 u88 88),Z1355,Z1355⟩,⟨Z2461,Z7040,Z2461,Z2461⟩,Z3710⟩,⟨⟨(R u65 Z431 65),(R Z5676 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1815 u100 100),Z6484,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2686 20),(R Z7293 u80 80),(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5809 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 Z2058 104),Z6747,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2964 121),Z7609,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4713 u124 124)⟩,⟨⟨(R u20 Z982 20),Z6040,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2247,Z6867,Z2247,Z2247⟩,Z3445,(R Z5233 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5292,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1074,Z6100,Z1074,Z1074⟩,⟨(R (R Z2320 u46 46) u61 61),Z6901,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3530⟩,⟨⟨Z295,(R Z5477 u91 91),Z295,Z295⟩,⟨(R u1 Z1672 1),(R Z6340 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z7092,Z2560,Z2560⟩,Z3780⟩,⟨⟨(R Z545 u91 91),(R Z5716 u127 127),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1895,Z6622,Z1895,Z1895⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7400 u80 80) u88 88),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4478 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5855 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2131,(R Z6779 u80 80),Z2131,Z2131⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7705 u88 88),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4951 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5339 u90 90) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1128 u88 88) u94 94),Z6162,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u126 Z2386 126),Z6953,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3577⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5508 u91 91) u124 124) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1726,Z6386,Z1726,Z1726⟩,⟨Z2612,Z7149,Z2612,Z2612⟩,Z3833⟩,⟨⟨Z628,(R Z5749 u127 127),Z628,Z628⟩,⟨(R u104 Z1951 104),Z6698,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2857 120),Z7498,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4566⟩,⟨⟨(R u20 Z877 20),Z5968,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2186,Z6804,Z2186,Z2186⟩,⟨Z3321,Z7806,Z3321,Z3321⟩,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5380 u90 90) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,Z6218,Z1235,Z1235⟩,⟨Z2431,(R Z6988 u88 88),Z2431,Z2431⟩,Z3665⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5656 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1767,Z6434,Z1767,Z1767⟩,⟨Z2664,(R Z7204 u88 88),Z2664,Z2664⟩,Z3880⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5782 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u7 Z1996 7),Z6731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7548,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4671 u127 127)⟩,⟨⟨Z943,Z6014,Z943,Z943⟩,⟨Z2234,(R Z6833 u88 88),Z2234,Z2234⟩,Z3388,(R (R Z5056 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5429 u91 91) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),Z6278,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u104 Z2485 104),Z7054,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3716⟩,⟨⟨Z460,(R (R Z5686 u100 100) u127 127),Z460,Z460⟩,⟨Z1822,(R Z6506 u88 88),Z1822,Z1822⟩,⟨Z2732,(R Z7303 u80 80),Z2732,Z2732⟩,Z4211⟩,⟨⟨(R u7 Z720 7),(R Z5821 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6751,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z3019 57),Z7614,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4730 u124 124) u127 127)⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6048,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2254,Z6879,Z2254,Z2254⟩,Z3455,(R (R Z5256 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5301 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z6114,Z1079,Z1079⟩,⟨Z2332,Z6924,Z2332,Z2332⟩,Z3545⟩,⟨⟨(R u7 Z304 7),(R (R Z5486 u91 91) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u65 Z1692 65),(R Z6348 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7100,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z5731 u127 127),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨Z1914,Z6638,Z1914,Z1914⟩,⟨(R u126 Z2816 126),(R Z7415 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5862 u124 124) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6786 u80 80),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7710 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5356 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R Z6174 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2393 126),(R Z6960 u88 88),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3595⟩,⟨⟨(R u71 Z330 71),(R Z5541 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1746,Z6396,Z1746,Z1746⟩,⟨Z2623,Z7159,Z2623,Z2623⟩,Z3841⟩,⟨⟨Z641,Z5757,Z641,Z641⟩,⟨Z1959,Z6714,Z1959,Z1959⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7508,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,Z4594⟩,⟨⟨Z909,Z5976,Z909,Z909⟩,⟨Z2194,Z6811,Z2194,Z2194⟩,⟨Z3326,Z7820,Z3326,Z3326⟩,(R Z5027 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5395 u90 90) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1279 121),Z6232,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2448 u127 127),Z7013,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3671⟩,⟨⟨(R u1 Z392 1),(R Z5663 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1788,Z6442,Z1788,Z1788⟩,⟨Z2669,Z7224,Z2669,Z2669⟩,Z3935⟩,⟨⟨Z687,Z5790,Z687,Z687⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6735,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2956 121),Z7562,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4687 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z6022,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2238,Z6857,Z2238,Z2238⟩,Z3415,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5447 u91 91) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6294 u80 80),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2509 57),Z7061,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3732⟩,⟨⟨Z473,(R (R Z5692 u100 100) u127 127),Z473,Z473⟩,⟨Z1832,(R Z6518 u88 88),Z1832,Z1832⟩,⟨(R (R Z2744 u54 54) u61 61),Z7329,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4247 u124 124)⟩,⟨⟨(R u71 Z746 71),Z5828,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3029 57),Z7619,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4922 u91 91)⟩,⟨⟨Z1046,Z6056,Z1046,Z1046⟩,⟨(R Z2265 u12 12),(R Z6886 u80 80),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3470,(R Z5267 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5277,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,Z6076,Z1056,Z1056⟩,⟨(R u76 Z2281 76),Z6893,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3512⟩,⟨⟨Z287,(R (R Z5462 u91 91) u124 124),Z287,Z287⟩,⟨(R Z1498 u94 94),(R (R Z6306 u80 80) u88 88),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2541 121),(R Z7074 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩,⟨⟨(R Z491 u90 90),(R (R Z5700 u100 100) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1841 u40 40),(R Z6528 u88 88),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2767,Z7375,Z2767,Z2767⟩,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5841 u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R Z7639 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5309 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z6126 u88 88),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2345,(R Z6938 u80 80),Z2345,Z2345⟩,Z3566⟩,⟨⟨(R u71 Z318 71),(R (R Z5493 u91 91) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u65 Z1703 65),(R Z6358 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z7110,Z2596,Z2596⟩,Z3805⟩,⟨⟨Z599,(R Z5737 u127 127),Z599,Z599⟩,⟨Z1923,Z6658,Z1923,Z1923⟩,⟨Z2838,(R (R Z7442 u80 80) u88 88),Z2838,Z2838⟩,Z4530⟩,⟨⟨(R u65 Z851 65),Z5954,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2171,Z6794,Z2171,Z2171⟩,⟨(R (R Z3237 u31 31) u61 61),(R Z7719 u88 88),(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5371 u90 90) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6184,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2404,Z6969,Z2404,Z2404⟩,Z3645⟩,⟨⟨(R u7 Z335 7),(R Z5570 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1759 u100 100),(R Z6408 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2646,Z7181,Z2646,Z2646⟩,Z3861⟩,⟨⟨Z650,Z5768,Z650,Z650⟩,⟨(R u104 Z1966 104),(R Z6720 u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2945 57),(R Z7518 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4644 u124 124)⟩,⟨⟨(R Z915 u90 90),(R Z5988 u88 88),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2213,Z6817,Z2213,Z2213⟩,⟨Z3373,Z7830,Z3373,Z3373⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5407 u90 90) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6244,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2453 u127 127),Z7032,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3679⟩,⟨⟨(R u65 Z422 65),(R (R Z5671 u100 100) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1808,Z6468,Z1808,Z1808⟩,⟨Z2680,Z7270,Z2680,Z2680⟩,Z4098⟩,⟨⟨(R Z703 u94 94),(R Z5801 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2021 71),Z6744,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),(R Z7586 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4703 u124 124)⟩,⟨⟨(R u20 Z976 20),Z6032,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2243,Z6863,Z2243,Z2243⟩,Z3428,(R (R Z5220 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5288,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1070,Z6090,Z1070,Z1070⟩,⟨(R (R Z2316 u46 46) u61 61),Z6898,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨Z292,(R (R Z5471 u91 91) u124 124),Z292,Z292⟩,⟨Z1659,(R Z6324 u80 80),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z7082,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3775⟩,⟨⟨Z519,(R (R (R Z5707 u100 100) u124 124) u127 127),Z519,Z519⟩,⟨Z1885,Z6606,Z1885,Z1885⟩,⟨(R u126 Z2803 126),Z7387,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4415 u124 124)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5848 u124 124),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u121 Z2125 121),Z6775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3088 64),Z7672,(R u64 Z3088 64),(R u64 Z3088 64)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5325 u90 90) u91 91) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6154,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u126 Z2380 126),Z6947,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨(R u71 Z322 71),(R (R Z5502 u91 91) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1714,Z6374,Z1714,Z1714⟩,⟨Z2607,(R Z7126 u88 88),Z2607,Z2607⟩,Z3823⟩,⟨⟨Z620,(R Z5745 u124 124),Z620,Z620⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6690,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u120 Z2852 120),Z7494,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4552 u127 127)⟩,⟨⟨Z859,Z5962,Z859,Z859⟩,⟨Z2180,Z6800,Z2180,Z2180⟩,⟨Z3318,Z7800,Z3318,Z3318⟩,(R Z4998 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5376 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6202,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2418,Z6980,Z2418,Z2418⟩,Z3658⟩,⟨⟨(R u7 Z340 7),(R Z5582 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1763,Z6424,Z1763,Z1763⟩,⟨Z2661,(R Z7195 u80 80),Z2661,Z2661⟩,Z3866⟩,⟨⟨Z654,(R Z5777 u124 124),Z654,Z654⟩,⟨(R u7 Z1992 7),Z6728,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7542,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4667 u124 124)⟩,⟨⟨(R u20 Z922 20),Z6004,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2226,Z6825,Z2226,Z2226⟩,⟨Z3384,Z7851,Z3384,Z3384⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5414 u90 90) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1361,Z6262,Z1361,Z1361⟩,⟨(R u64 Z2464 64),(R Z7042 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3712⟩,⟨⟨Z436,(R (R Z5678 u100 100) u124 124),Z436,Z436⟩,⟨(R Z1816 u100 100),Z6492,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u120 Z2693 120),(R Z7294 u80 80),(R u120 Z2693 120),(R u120 Z2693 120)⟩,(R Z4120 u127 127)⟩,⟨⟨(R u7 Z710 7),(R Z5812 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6748,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7610,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4714 u124 124)⟩,⟨⟨(R u20 Z983 20),(R Z6042 u80 80),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2248,Z6868,Z2248,Z2248⟩,Z3446,(R Z5234 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1075,Z6108,Z1075,Z1075⟩,⟨Z2323,Z6909,Z2323,Z2323⟩,Z3531⟩,⟨⟨Z296,(R (R Z5479 u91 91) u124 124),Z296,Z296⟩,⟨(R u1 Z1674 1),(R Z6342 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2563,Z7093,Z2563,Z2563⟩,Z3782⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R Z5723 u124 124),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨Z1899,Z6626,Z1899,Z1899⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7403 u80 80),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4486 u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5856 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2136,(R Z6780 u80 80),Z2136,Z2136⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7706 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R Z4954 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5352 u90 90) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z6164,Z1129,Z1129⟩,⟨(R u126 Z2388 126),Z6955,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨(R u71 Z327 71),(R (R Z5530 u100 100) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1729,Z6390,Z1729,Z1729⟩,⟨Z2613,Z7151,Z2613,Z2613⟩,Z3835⟩,⟨⟨Z629,(R (R Z5752 u124 124) u127 127),Z629,Z629⟩,⟨(R u104 Z1952 104),Z6702,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 Z2858 120),Z7499,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4582 u124 124)⟩,⟨⟨(R u20 Z879 20),(R Z5970 u80 80),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z2187,Z6805,Z2187,Z2187⟩,⟨Z3322,Z7813,Z3322,Z3322⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5381 u90 90) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),Z6222,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2432,(R Z6989 u88 88),Z2432,Z2432⟩,Z3666⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5658 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1770,Z6436,Z1770,Z1770⟩,⟨Z2665,Z7207,Z2665,Z2665⟩,Z3881⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5784 u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u7 Z1997 7),Z6732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7549,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4674⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z6016,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2235,(R Z6835 u88 88),Z2235,Z2235⟩,Z3390,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5430 u91 91) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1447,Z6284,Z1447,Z1447⟩,⟨(R u104 Z2491 104),Z7055,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3719⟩,⟨⟨(R Z462 u12 12),(R Z5687 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1826,(R Z6508 u88 88),Z1826,Z1826⟩,⟨Z2735,Z7313,Z2735,Z2735⟩,Z4224⟩,⟨⟨(R u7 Z723 7),(R Z5822 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6756,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u57 Z3020 57),Z7615,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4731 u124 124) u127 127)⟩,⟨⟨(R (R u20 Z996 20) u28 28),Z6050,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2256,Z6880,Z2256,Z2256⟩,Z3456,(R (R Z5257 u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5302 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z6116,Z1082,Z1082⟩,⟨Z2334,Z6925,Z2334,Z2334⟩,Z3546⟩,⟨⟨(R u7 Z306 7),(R (R Z5487 u91 91) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u65 Z1694 65),Z6350,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2584 u58 58),Z7103,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3787⟩,⟨⟨(R u76 Z587 76),Z5732,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1919,Z6642,Z1919,Z1919⟩,⟨(R u126 Z2818 126),(R Z7416 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5864 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6787 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),(R Z7712 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5357 u90 90) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z6176 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2394 126),Z6963,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3596⟩,⟨⟨(R u71 Z331 71),(R Z5550 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1755,Z6400,Z1755,Z1755⟩,⟨Z2632,Z7160,Z2632,Z2632⟩,Z3854⟩,⟨⟨Z644,(R Z5759 u124 124),Z644,Z644⟩,⟨(R u104 Z1961 104),Z6715,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2916 104) 120),Z7510,(R u120 (R u104 Z2916 104) 120),(R u120 (R u104 Z2916 104) 120)⟩,(R Z4614 u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5978,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2196,Z6812,Z2196,Z2196⟩,⟨Z3353,Z7822,Z3353,Z3353⟩,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5396 u90 90) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1280 121),(R Z6234 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2449,Z7016,Z2449,Z2449⟩,Z3672⟩,⟨⟨(R u1 Z398 1),(R Z5665 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1790,Z6444,Z1790,Z1790⟩,⟨(R u20 Z2670 20),(R Z7240 u88 88),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3939⟩,⟨⟨Z696,(R Z5794 u124 124),Z696,Z696⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6737 u88 88),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2957 121),(R Z7580 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4688 u124 124)⟩,⟨⟨(R Z969 u91 91),Z6024,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2239,Z6859,Z2239,Z2239⟩,Z3422,(R (R Z5206 u90 90) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z5449 u91 91) u100 100),Z247,Z247⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6296 u80 80),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7064,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R u76 Z477 76),(R Z5693 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1833,(R Z6520 u88 88),Z1833,Z1833⟩,⟨(R Z2745 u61 61),(R Z7346 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R Z4248 u124 124)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5830 u124 124),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u57 Z2089 57),Z6761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3030 57),Z7621,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4928⟩,⟨⟨Z1050,(R Z6058 u88 88),Z1050,Z1050⟩,⟨(R Z2268 u12 12),Z6887,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3471,Z5270⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27045 ok27045)
