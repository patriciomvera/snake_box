import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s39224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211569) (lf 8781623057767711047736) (lf 90117)) (node (lf 8338730055520019054755) (lf 102266795671606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571876035) (lf 981901275455766612) (lf 125907571876035) (lf 125907571876035)) (node (lf 1827033) (lf 1130534363252768862) (lf 1827033) (lf 1827033))) (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 16644030584) (lf 103915728511141) (lf 103915728511141)) (node (lf 129206509478091) (lf 1103463281961631756) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498250) (lf 8191291192222633558024) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 14161191059) (lf 85770362912792) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 918834384642506806) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027432137) (lf 137998776467478) (lf 14027432137) (lf 14027432137)) (node (lf 2056437) (lf 7010591491709087449108) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957989897410068490) (lf 1080981565829988376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 963886874261880896) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865689) (lf 134701583761450) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 8781623041275036631066) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3350935) (lf 8191291225207982391364) (lf 1204363)) (node (lf 1026919682631049348) (lf 13422362688) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412670170696942895236) (lf 9150612001129799385178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15772442819) (lf 7969660047360073564168) (lf 15772442819) (lf 15772442819))) (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 7896161321232462676012) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301387) (lf 1130514566540247052) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 7969660049559096819724) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 1032216) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 8634058111277509328950) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916739) (lf 1130534358689366042) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 8191327227616722354196) (lf 2007269) (lf 2007269))) (node (node (lf 15944730714125) (lf 131951865233436) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 1117018059967332416) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 1130507972423172152) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 6789167522324991524902) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 1071971067906293840) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 131954818023496) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 9150666053121420951658) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616103) (lf 7674593206973476683784) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 98965375664180) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 918833285130879028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1130496974890811412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 765688909446594572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84022336846697872777953286) (lf 1116992771199516696) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 1116994970222854202) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 1103503965503078436) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121032793) (lf 7010591492808599076886) (lf 8121032793) (lf 8121032793))) (node (node (lf 2080595991) (lf 981870486714056732) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 8855401035659521736776) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810651) (lf 1103500668712976446) (lf 1810651) (lf 1810651)) (node (lf 3227927) (lf 7969822195638356869162) (lf 3227927) (lf 3227927)))) (node (node (node (lf 40133852209157) (lf 3244383) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 14362329174) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 1130500272620437512) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 828737105206640648) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187981) (lf 918844284475113544) (lf 1187981) (lf 1187981)) (node (lf 131953275027600) (lf 9150611980239078457396) (lf 131953275027600) (lf 131953275027600)) (node (lf 1827023) (lf 1130488178931875862) (lf 1827023) (lf 1827023)) (node (lf 7584161873) (lf 6789077440436839301140) (lf 7584161873) (lf 7584161873))) (node (node (lf 31337759301641) (lf 954873077803057176) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136309) (lf 1035930177333149754) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564384919) (lf 1130522264866586662) (lf 14564384919) (lf 14564384919)) (node (lf 2007229) (lf 8781623039076013375510) (lf 2007229) (lf 2007229))) (node (node (lf 1302685) (lf 102266124582956) (lf 1302685) (lf 1302685)) (node (lf 15235326147) (lf 963882478899740748) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 1130517869235929162) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227941) (lf 882802290967740464) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 8781532989073698357310) (lf 155655)) (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747322053) (lf 1053958869493825620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 6051162634893771505672) (lf 1810641) (lf 1810641))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 819749698637578284) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043708269824413548682) (lf 1130488178260787212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9224444022773874507946) (lf 1071931485487693832) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 12013756563) (lf 12482723864) (lf 12013756563) (lf 12013756563)) (node (lf 1387139475112755220) (lf 1053942375476887606) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027432081) (lf 1130494776270176282) (lf 14027432081) (lf 14027432081)) (node (lf 2056439) (lf 8191183112428646236180) (lf 2056439) (lf 2056439))) (node (node (lf 102814874558611) (lf 1080983764853276696) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276715) (lf 1117009263874179136) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564384981) (lf 1130507971886301232) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 6789194542823244169252) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3227973) (lf 972885278631592004) (lf 1597587)) (node (lf 10847144907794593103878) (lf 15301640256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430101705) (lf 9150639022727563657306) (lf 14430101705) (lf 14430101705)) (node (lf 57731139018789) (lf 7674521149379438624776) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980976582794) (lf 119856096296984) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8855419034664868462636) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1103503963892465676) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 6051207673089068548108) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 819754091852234776) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 8634112154473037873206) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 1130496975964553252) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 7969687076654419230742) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537361549) (lf 810733699129049116) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244511) (lf 1080992560946430016) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558295504352788506) (lf 1103496270263746616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 7231952430489609371686) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 96218878664867) (lf 117661435084876) (lf 96218878664867) (lf 96218878664867)) (node (lf 57729259970569) (lf 1103458883646619656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7674611221371986198536) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433759) (lf 981884783653765174) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 1080962874132135988) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376005711) (lf 1103486372243030036) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 7453313345080875483148) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517546408279781031942) (lf 981886979388424216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 8043699252721969889338) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 7231979443291280621590) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375596055) (lf 9150485866255372320796) (lf 6375596055) (lf 6375596055)) (node (lf 105015575691422) (lf 981894678385999944) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810645) (lf 138001460822078) (lf 1810645) (lf 1810645)) (node (lf 3162395) (lf 855777394668585002) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 3342687) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 126459138850916) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 1130507969201946632) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 855758702970912776) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11879456905) (lf 119855223881735) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1080962875072053300) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 1130496975025029142) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191877809) (lf 675621314945531924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945329673) (lf 1117002666804314136) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 1116994970625966138) (lf 35737953542169) (lf 35737953542169)) (node (lf 14967038103) (lf 1130534359494672422) (lf 14967038103) (lf 14967038103)) (node (lf 1126034063100707004) (lf 7674674281662374150170) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1026932873683042380) (lf 14161633475) (lf 14161633475)) (node (lf 105785658223678075989245982) (lf 138002266128458) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227943) (lf 7231979461982978293816) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3359031) (lf 936853183077679166) (lf 286739)) (node (lf 125906229502117) (lf 12214845494) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 8634058128869695373398) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 7453115184498247565320) (lf 7181475939) (lf 7181475939))) (node (node (lf 80999653353768227677749252) (lf 3342703) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 8633913990591875072044) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058124478159274122) (lf 1130496974353940492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 6124985642184786214924) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 14227767320) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 900819989488533558) (lf 99517816152213) (lf 99517816152213)) (node (lf 16174948497) (lf 1130507970409906202) (lf 16174948497) (lf 16174948497)) (node (lf 2056419) (lf 7453367392674450538516) (lf 2056419) (lf 2056419))) (node (node (lf 120409073901723) (lf 128651317035032) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1080981565829988416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885015) (lf 1103496269726875696) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 7674674287159932289060) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3162443) (lf 7969930299621600002122) (lf 872488965)) (node (lf 127005875364007) (lf 16643981376) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909071) (lf 1035953267077333092) (lf 15503909071) (lf 15503909071)) (node (lf 125909316706469) (lf 7674539163777948139528) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253963) (lf 524299) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 1053936879261270060) (lf 12819243183) (lf 12819243183)) (node (lf 114912724033677) (lf 1103512759985618956) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 7453160222693544607756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248530) (lf 918833285130780696) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93696104730989123407855638) (lf 1080963974583681078) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972254741) (lf 1103486373316771876) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 6789140491931134230550) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914386186381) (lf 819740898383806492) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576148527) (lf 131949851967552) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245066907) (lf 1130525564609478712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8191183122324250886182) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 129204227498147) (lf 13691240524) (lf 129204227498147) (lf 129204227498147)) (node (lf 57730333745161) (lf 1103464381204840456) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 7969786148149640167432) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187857) (lf 918836587893719098) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 8412634130898297126964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7449862223) (lf 1103496267847827476) (lf 7449862223) (lf 7449862223)) (node (lf 1080995317913600174) (lf 7969849200743446724620) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 100066162565266) (lf 112155286831128) (lf 100066162565266) (lf 100066162565266)) (node (lf 9076653869361651925158) (lf 8634031091878768312378) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 1103483074916057126) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 7453367393773962166294) (lf 2056427) (lf 2056427))) (node (node (lf 1564831) (lf 9150539909450900865052) (lf 1564831) (lf 1564831)) (node (lf 1441187619047669808) (lf 1035937873914544200) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832803997) (lf 1130514570298343492) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 972870984980430890) (lf 3293467) (lf 3293467)))) (node (node (node (lf 109960827576452) (lf 3424613) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 15301853284) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979639883) (lf 1103496267042521096) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098538) (lf 7969876220142187741192) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14027202705) (lf 136348771008632) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 7527109351664846848054) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540220432) (lf 1103489670912180246) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1085498367919390896) (lf 6493992585651732906004) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 50029859676187) (lf 1117004865827602456) (lf 50029859676187) (lf 50029859676187)) (node (lf 11511308769138242404376) (lf 1080973869248479296) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 48934106603593) (lf 1130507971483648042) (lf 48934106603593) (lf 48934106603593)) (node (lf 69826438225983) (lf 855768598575562778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1117004866230616140) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967038159) (lf 134704133898320) (lf 14967038159) (lf 14967038159)) (node (lf 3162411) (lf 7674728341350577111096) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1071961172301643838) (lf 1138821)) (node (lf 1026919682631049378) (lf 128655343566906) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377182341) (lf 9150639020528540401750) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789603) (lf 6789068426640514777096) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 94566456229932) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1103486371706159116) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 15435874328) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 8634031089679745056822) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 1130517866014703642) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 94568469331996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107381) (lf 1080983764853276736) (lf 12685107381) (lf 12685107381)) (node (lf 136903762026697) (lf 1130525564072607792) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 7969849213937586257956) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8781623067663315697738) (lf 1409392645)) (node (lf 126456052433063) (lf 117661166649416) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200178888) (lf 9150639029324633423974) (lf 126458200178888) (lf 126458200178888)) (node (lf 1099004218327990436) (lf 6493992579054663139336) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 837764092583575559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 819754096684089396) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 1130488178797658132) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110621361578709332299202606) (lf 6789140486433576091660) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1237015) (lf 837769590141796376) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 963872580610555962) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531270608053633044) (lf 1130514568150859812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 747680008495218710) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684861581) (lf 9150422815860589019164) (lf 12684861581) (lf 12684861581)) (node (lf 96114251527134608588390430) (lf 9150503904843137646664) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9224371956933029675162) (lf 1103489673596534846) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 882796793409601574) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 129205167022243) (lf 136353669906516) (lf 129205167022243) (lf 129205167022243)) (node (lf 13490495625) (lf 1130493675550572552) (lf 13490495625) (lf 13490495625)) (node (lf 62129454243913) (lf 7231952413996934955016) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288473609) (lf 102263910547514) (lf 3288473609) (lf 3288473609)) (node (lf 97318457409680) (lf 954862085505450036) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040730831) (lf 1130525562193559572) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 8781587004781436207116) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851410) (lf 131948912050200) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 8634058113476532584506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 1130514568285077542) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056413) (lf 7674755344256643710998) (lf 2056413) (lf 2056413))) (node (node (lf 14966579355) (lf 981870489130188828) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 1117002667207360584) (lf 6644392003) (lf 6644392003)) (node (lf 69825364451415) (lf 1130525565414785092) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 7674674293757002055728) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109960827576452) (lf 3228009) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915460059301) (lf 136355146301546) (lf 103915460059301) (lf 103915460059301)) (node (lf 99740291233317385855918090) (lf 1130525561388253192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411962059) (lf 7674755336560062316552) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1812127763) (lf 837755296490422296) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 8855274924974350483510) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 1103500666028621846) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 6494019607249497178132) (lf 811059) (lf 811059))) (node (node (lf 85231410240267290920763402) (lf 1080980466318344216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136351858475188) (lf 1026932871938015296) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106505241) (lf 1103496269324222506) (lf 48934106505241) (lf 48934106505241)) (node (lf 991345) (lf 7969930273233320935450) (lf 991345) (lf 991345))) (node (node (lf 12013854883) (lf 12080119860) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 9150548947436481200212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 134704670769240) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309867) (lf 8191291218610912624696) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 7674728344649111994430) (lf 155653)) (node (lf 1351717) (lf 12214337590) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 1827025) (lf 134706147213416) (lf 1827025) (lf 1827025))) (node (node (lf 1155211) (lf 3457387) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 9150395803058917769260) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 1130484879725854732) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444023324234498218) (lf 936823496263729160) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 10403111059) (lf 11543085080) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869908) (lf 954863182198341686) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 132505178579145) (lf 1130534358420930582) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 7231952420594004721684) (lf 2007267) (lf 2007267))) (node (node (lf 87421711769747) (lf 1117010363385823256) (lf 87421711769747) (lf 87421711769747)) (node (lf 1414164371814629402) (lf 981901273039798336) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426767385) (lf 138000118644778) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3408193) (lf 936856481612562500) (lf 1335435)) (node (lf 1368103) (lf 14227767360) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8855473103149164445786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 666607518621007880) (lf 15772442787) (lf 15772442787))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 9150539918246993887276) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323595) (lf 1103496267310956556) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856929895) (lf 8191020978444014092300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283283) (lf 900814488306286616) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 8855419040162426601526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 972858890352525332) (lf 2007253) (lf 2007253))) (node (node (lf 156132597514260) (lf 10470015004) (lf 156132597514260) (lf 156132597514260)) (node (lf 12684992669) (lf 125352782102592) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275530) (lf 1103489673193881656) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 7453250308979743342630) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9463472261) (lf 3293521) (lf 999917871512141912) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 136352864600136) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1080992561886003306) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911075) (lf 747672311913824264) (lf 16040911075) (lf 16040911075))) (node (node (lf 1302667) (lf 837769590141796359) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 954862082686713908) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1103478675661520916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058063) (lf 7674638245168773726220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84023517438318590189256710) (lf 100064014286872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 102263037624378) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 1130525563267301412) (lf 119311307415701) (lf 119311307415701)) (node (lf 66527500640313) (lf 7674674279463350894614) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228112411) (lf 1080949679992602652) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 9150548940839411433544) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832853205) (lf 1130522266477199422) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 828755796904312874) (lf 3277079) (lf 3277079)))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 128657491050586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502109321) (lf 1103483072902791176) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642313) (lf 7231979435594699227144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456909) (lf 981896878281670732) (lf 11879456909) (lf 11879456909)) (node (lf 131953275011216) (lf 9150620987438333214772) (lf 131953275011216) (lf 131953275011216)) (node (lf 1958095) (lf 1103472078725873686) (lf 1958095) (lf 1958095)) (node (lf 7584161841) (lf 7010438369321756573716) (lf 7584161841) (lf 7584161841))) (node (node (lf 48929945346057) (lf 963880277192015896) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 8855491099955487916090) (lf 35737953558553) (lf 35737953558553)) (node (lf 14967038163) (lf 1130525563401519142) (lf 14967038163) (lf 14967038163)) (node (lf 1941725) (lf 7969732114849716273178) (lf 1941725) (lf 1941725))) (node (node (lf 1286289) (lf 11543248940) (lf 1286289) (lf 1286289)) (node (lf 1663171) (lf 9150566957436944203852) (lf 1663171) (lf 1663171)) (node (lf 12913288357382577635358) (lf 1130522267282505802) (lf 12913288357382577635358) (lf 12913288357382577635358)) (node (lf 3309861) (lf 7969903263730184568880) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3473717) (lf 7969903271426765963326) (lf 286727)) (node (lf 99517413499043) (lf 117659958689846) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 9150666041026793046100) (lf 125907840344261) (lf 125907840344261)) (node (lf 1777873) (lf 6272523563778688778248) (lf 1777873) (lf 1777873))) (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 7379535393577343860780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 1130493675819008012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 5534689831825006821388) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 524312) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447603) (lf 1116992771199598646) (lf 103916265447603) (lf 103916265447603)) (node (lf 132505178579089) (lf 1130496975293464602) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023651) (lf 828743702276407316) (lf 2023651) (lf 2023651))) (node (node (lf 120407060603027) (lf 1117012562409111576) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 116556688949312) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764553) (lf 1103489672657010736) (lf 119311441764553) (lf 119311441764553)) (node (lf 3293443) (lf 792723701350400036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3260741) (lf 8781623064364780814404) (lf 1597603)) (node (lf 10847144912193109417990) (lf 15435874368) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503843529) (lf 1053962168028708954) (lf 15503843529) (lf 15503843529)) (node (lf 1603338648727339076) (lf 7969669054559328321544) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046286980775231620) (lf 85771236130844) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 9150566939844758159404) (lf 7449600047) (lf 7449600047)) (node (lf 121509793849485) (lf 1130525561656688652) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826572574767) (lf 6272568601973985820684) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117110136283269) (lf 837768490630152216) (lf 117110136283269) (lf 117110136283269)) (node (lf 30239992635415) (lf 8855491097756464660534) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569875) (lf 1103478676735262756) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 8191048005539336503318) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684861595) (lf 8043591149838238384156) (lf 12684861595) (lf 12684861595)) (node (lf 69823350956091) (lf 1117021358502264896) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610379350219) (lf 1130517868027969592) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 7453313359374526644262) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 119860458373196) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333810761) (lf 1130480481410842632) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 765686710423339016) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695903) (lf 1053942377691824182) (lf 1695903) (lf 1695903)) (node (lf 62125695672337) (lf 1116991671687970868) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449747535) (lf 1130507970007253012) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913796814) (lf 7674674273965792755724) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 100615985488019) (lf 1053944574500093976) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322647) (lf 8633995063081749282874) (lf 135802505322647) (lf 135802505322647)) (node (lf 9002984002601856041108) (lf 1130496976098770982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437688) (lf 7969849206241004863510) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 9150611991234194735176) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1810637) (lf 1103512763341062206) (lf 1810637) (lf 1810637)) (node (lf 3195163) (lf 882798992432857130) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143286557491204) (lf 3514795) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 128658162139236) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 1103489669972656136) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860028488) (lf 8781505937789120135176) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 14026940553) (lf 119856096591962) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 1116991672091082804) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 1130500273559961622) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057660081) (lf 6789095454835348815892) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 48932092846101) (lf 109959619084312) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524816023605) (lf 918844280247222336) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577650839) (lf 1103478677137915946) (lf 16577650839) (lf 16577650839)) (node (lf 8523735135) (lf 7969822186842263846938) (lf 8523735135) (lf 8523735135))) (node (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 9150639015030982262860) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1130534361910591562) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 7674701319752812838968) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 8781587032269226901566) (lf 548883)) (node (lf 125905692565637) (lf 12482773050) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 8855419057754612645974) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023779) (lf 7674476113383164837896) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709974640019669132) (lf 837764097147093036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1103478675124649996) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957))) (node (node (lf 46731190542357) (lf 14362001432) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 8043699250522946633782) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855378520966094717072) (lf 1103489671180615706) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056403) (lf 7674728321559367811092) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868947) (lf 1117024657037197336) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 1117010363385823296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043081) (lf 1130517867491098672) (lf 136903762043081) (lf 136903762043081)) (node (lf 3211529) (lf 7969822192339821985828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 936859780147445834) (lf 1409359877)) (node (lf 100067236438178) (lf 1032256) (lf 100067236438178) (lf 100067236438178)) (node (lf 117661570236610) (lf 1053967665586847844) (lf 117661570236610) (lf 117661570236610)) (node (lf 130307497435301) (lf 7969687068957837836296) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385055) (lf 16107044875) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1080958477025542188) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301325) (lf 1130534357749841932) (lf 121510062301325) (lf 121510062301325)) (node (lf 110621361578709332567834670) (lf 7674521151578461880332) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954862087049461892) (lf 1053941275965161496) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 1116992771602710582) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522516036) (lf 1130507971080994852) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130791) (lf 7969732112650693017622) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312397) (lf 7822239228152575868956) (lf 10537312397) (lf 10537312397)) (node (lf 69823216705591) (lf 136347898544192) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245001371) (lf 134702523285560) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 828753597881057318) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 117661971955796) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098593321028) (lf 1130485978969063432) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66527500755045) (lf 792708308187611144) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 9150503893848021368884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14027448523) (lf 1130517865612050452) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 7674755338759085572108) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117658348609682) (lf 116553870213144) (lf 117658348609682) (lf 117658348609682)) (node (lf 9076653869361651925142) (lf 9150539925943575281722) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 1130504672680280102) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056411) (lf 7674728322658879438870) (lf 2056411) (lf 2056411))) (node (node (lf 1826975) (lf 954848891365916700) (lf 1826975) (lf 1826975)) (node (lf 1597507) (lf 8855491107652069310536) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 1103496271069052996) (lf 14832738461) (lf 14832738461)) (node (lf 3326235) (lf 8781623050071129653290) (lf 3326235) (lf 3326235)))) (node (node (node (lf 109960827576452) (lf 3457381) (lf 109960827576452) (lf 109960827576452)) (node (lf 103915728511147) (lf 131956831289446) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979607107) (lf 1130517864806744072) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545428901930) (lf 8191237149027105013768) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1204243) (lf 10469212184) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 7896044233139708969014) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226540187664) (lf 1130514567211335702) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507124760752) (lf 6789140490831622602772) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 50029725442067) (lf 963886874261880856) (lf 50029725442067) (lf 50029725442067)) (node (lf 136901614297269) (lf 1117002666804314176) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 1103489672254357546) (lf 66526426882133) (lf 66526426882133)) (node (lf 1040505) (lf 7674728324857902694426) (lf 1040505) (lf 1040505))) (node (node (lf 12013838499) (lf 136350985551916) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 8412679184486756958292) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967038111) (lf 1103512764549021776) (lf 14967038111) (lf 14967038111)) (node (lf 3195179) (lf 882806689014251576) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 7674755369545411149892) (lf 1204357)) (node (lf 1026915284114751620) (lf 131953878499386) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 1053959969005453398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772475619) (lf 7010429355525432049672) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 7822320301741961707564) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7231790286609372577804) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980732527781374738436) (lf 15704342552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759972) (lf 9150539923744552026166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107619411) (lf 1130522264061280282) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 1117012562409111616) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 134701986414640) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 855774096133701668) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3490125) (lf 972891875701358672) (lf 2483134469)) (node (lf 1035927981531652258) (lf 125357748158536) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200178882) (lf 9150666050922397696102) (lf 126458200178882) (lf 126458200178882)) (node (lf 9003074083391570215076) (lf 6789140484234552836104) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 837764098019508268) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 7822257255745224917044) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 1103472078591655956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361574202983892762670) (lf 7969732107153134878732) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 30238650343447) (lf 100059853537304) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 981886979388473402) (lf 135802505339063) (lf 135802505339063)) (node (lf 1531272257522401300) (lf 1103496268921569316) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16577781943) (lf 6494019608349008805910) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832345229) (lf 837755301054070812) (lf 14832345229) (lf 14832345229)) (node (lf 96114251522628260181950494) (lf 7896161336625625464904) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9224371956933029609626) (lf 1130511271360757822) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 936839988938145830) (lf 3326229) (lf 3326229)))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 6862972516324592599178) (lf 14228111444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 1130494775062216712) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 7674674271766769500168) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957257) (lf 126450682822667) (lf 5435957257) (lf 5435957257)) (node (lf 131953275027628) (lf 8855419039062914973748) (lf 131953275027628) (lf 131953275027628)) (node (lf 1695947) (lf 134700107366420) (lf 1695947) (lf 1695947)) (node (lf 62129856913457) (lf 8191327223218675843084) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 136347495432216) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 8855419042361449857082) (lf 1515577) (lf 1515577)) (node (lf 14564384979) (lf 1103496269055787046) (lf 14564384979) (lf 14564384979)) (node (lf 2056381) (lf 7969930271034297679894) (lf 2056381) (lf 2056381))) (node (node (lf 12819095703) (lf 9150611967044938924060) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 8412670172889455689804) (lf 1614019) (lf 1614019)) (node (lf 69825364451407) (lf 134703328591940) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 7969849220534656024624) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106507) (lf 3309929) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 15704506474) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 134699302060040) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962027) (lf 7969903241739952013320) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10134659219) (lf 85766202163224) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9150422830154240180278) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 1130522263792844822) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 7969759133148945661972) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179096) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16644513974) (lf 1053954470104891456) (lf 16644513974) (lf 16644513974)) (node (lf 66526426882073) (lf 1130517867088445482) (lf 66526426882073) (lf 66526426882073)) (node (lf 991297) (lf 936833391868379162) (lf 991297) (lf 991297))) (node (node (lf 15235080355) (lf 131953475846196) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115941660810297348) (lf 963886876946251860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967087313) (lf 1130534362850115672) (lf 14967087313) (lf 14967087313)) (node (lf 3326251) (lf 936849884542795832) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 7969876249829001691198) (lf 286725)) (node (lf 55528894341157) (lf 109963377180726) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311491) (lf 9150621005030519259220) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832836817) (lf 138004682096744) (lf 14832836817) (lf 14832836817))) (node (node (lf 1269899) (lf 3506539) (lf 1269899) (lf 1269899)) (node (lf 103915728511117) (lf 8043600165833586163756) (lf 103915728511117) (lf 103915728511117)) (node (lf 129206375243971) (lf 1130485979237498892) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234301610) (lf 972852293282758664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 12080021528) (lf 12013723795) (lf 12013723795)) (node (lf 11363446580124630417428) (lf 963870381587300406) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 114912724066449) (lf 1103472078994309146) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007251) (lf 7674674278363839266836) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 117656200593432) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 1053958868151468096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691760790363645214744) (lf 1130534359763107882) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3252619) (lf 6789167521225479897124) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3547567) (lf 8781587035567761784900) (lf 1597579)) (node (lf 56628540203047) (lf 14362001472) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167501956) (lf 1035947769519194202) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8634112179769926238370) (lf 6789077433839769534472) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8412679162496524402732) (lf 7449468971) (lf 7449468971)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574827) (lf 666609717644263436) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 99516339626117) (lf 954857684640038936) (lf 99516339626117) (lf 99516339626117)) (node (lf 1499191) (lf 981884782781349942) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 1130494776941264932) (lf 14698602707) (lf 14698602707)) (node (lf 2007221) (lf 8781623037976501747732) (lf 2007221) (lf 2007221))) (node (node (lf 156132597465100) (lf 7527046286976412385308) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 1080990361923141696) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 1103492971728814136) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 6789194543922755797030) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 8781650096957661364312) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 13422805064) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57730333745221) (lf 1117021358905032810) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 6494019600652427411464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433739) (lf 837769595577647158) (lf 1433739) (lf 1433739)) (node (lf 62126769446959) (lf 981883680853590068) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695823) (lf 1130500273425743892) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 7969786150348663422988) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546404981246148614) (lf 102258876825624) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 8043681238323460374586) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 134701181108260) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872496543862660726840) (lf 7969822184643240591382) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6375596059) (lf 1116978477548437532) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192414) (lf 963880279876485192) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832853197) (lf 1130525565012131902) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7453340383171314171946) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9739988966106397196292) (lf 3293535) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 131956025983066) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1130504670667014152) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282160193960349040712) (lf 7674701293364533772296) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14026940557) (lf 112159515197516) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 9150639001836842729524) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 1130493676490096662) (lf 16040845519) (lf 16040845519)) (node (lf 62129454063665) (lf 7674521155976508391444) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48932092846103) (lf 981894675969933336) (lf 48932092846103) (lf 48932092846103)) (node (lf 66524816023607) (lf 1053944575842664506) (lf 66524816023607) (lf 66524816023607)) (node (lf 14430134423) (lf 134701315325990) (lf 14430134423) (lf 14430134423)) (node (lf 1941693) (lf 6789149501329412243482) (lf 1941693) (lf 1941693))) (node (node (lf 10604478608) (lf 109962706092076) (lf 10604478608) (lf 10604478608)) (node (lf 1728707) (lf 981896877409255500) (lf 1728707) (lf 1728707)) (node (lf 12913288357382577569822) (lf 1130525565817438282) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 7969930285327948841008) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3506485) (lf 909831585313407038) (lf 155659)) (node (lf 125906229436579) (lf 119858981978166) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342661) (lf 1080980467258097748) (lf 112713432342661) (lf 112713432342661)) (node (lf 122060556402896) (lf 6493884492663606050824) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 24740152582149) (lf 3285391) (lf 24740152582149) (lf 24740152582149)) (node (lf 8707709976289488486564) (lf 7527109346167288709164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058124478226456714) (lf 1130494775330652172) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726117) (lf 5682263784414951669772) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 13422362648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 100064014368822) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1130500273828397082) (lf 16174948553) (lf 16174948553)) (node (lf 2023635) (lf 7969849205141493235732) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 119855223881752) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911211163) (lf 981902372551442496) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 1130511270421233712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 7231952429390097743908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950750852) (lf 3342661) (lf 999906876395864132) (lf 873787397950750852)) (node (lf 88859811120685952352403462) (lf 15704342592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503909065) (lf 1080983765792981082) (lf 15503909065) (lf 15503909065)) (node (lf 1603338648727339044) (lf 675614717875765256) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253969) (lf 12214255627) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 981879285223211052) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871693) (lf 134699570495500) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324327) (lf 6493929530858903093260) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 810733704834072708) (lf 98960341893144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307581975) (lf 9150639002936354357302) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1130500274499485732) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798679) (lf 6272631657866327261206) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832345243) (lf 9150395794262824747036) (lf 14832345243) (lf 14832345243)) (node (lf 69823350956087) (lf 128651317035072) (lf 69823350956087) (lf 69823350956087)) (node (lf 121510733373595) (lf 1103500668310323256) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 7674674288259443916838) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 129204361732267) (lf 125358016593996) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 8781415865796572561416) (lf 16577781927) (lf 16577781927))) (node (node (lf 1695919) (lf 1080963973643681803) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 98964502741044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913796782) (lf 7969822179145682452492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782145171) (lf 102263037575192) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 8855355991966666555450) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 1103478676869480486) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521802424) (lf 8191210135125922136086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302683) (lf 8043735265026314502172) (lf 1302683) (lf 1302683)) (node (lf 35738356228145) (lf 8634112164368642523208) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810589) (lf 1130534361105285182) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 936842187961401386) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205143287027277830) (lf 3375461) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 131956697071716) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1130511267736879112) (lf 50032947060803) (lf 50032947060803)) (node (lf 1925227) (lf 7453367386077380771848) (lf 1925227) (lf 1925227))) (node (node (lf 1450129) (lf 126452293746699) (lf 1450129) (lf 1450129)) (node (lf 12282405043) (lf 837769590544482358) (lf 12282405043) (lf 12282405043)) (node (lf 12396576851988690042896) (lf 1103483073842315286) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 132507124990160) (lf 7969687075554907602964) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 48932092846089) (lf 1026932871938015256) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279119897) (lf 954873077803057216) (lf 66524279119897) (lf 66524279119897)) (node (lf 9076798002144061571222) (lf 1130500274902138922) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523735103) (lf 7969849208440028119066) (lf 8523735103) (lf 8523735103))) (node (node (lf 2886000675) (lf 126455380754476) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1053954471447314508) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1130522267685158992) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 7969849224932702535736) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3359035) (lf 972881980096708670) (lf 548899)) (node (lf 125906229436549) (lf 109963645616186) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 981902374967394390) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772459235) (lf 7969624018563054534664) (lf 15772459235) (lf 15772459235))) (node (node (lf 81000834017446539126980612) (lf 3391859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 1080958476085624876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 1130500272888872972) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801155093) (lf 14630469656) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447573) (lf 8486421108292781178934) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7969876226739257507860) (lf 2056371) (lf 2056371))) (node (node (lf 6862900449933387776138) (lf 131949851967512) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9224218816401005428890) (lf 117656200593472) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14564368585) (lf 1103500667773452336) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 828752498369429540) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 8191327257303536304202) (lf 2483101701)) (node (lf 126455515504802) (lf 112163608428616) (lf 126455515504802) (lf 126455515504802)) (node (lf 126457663258818) (lf 1080989263351119972) (lf 126457663258818) (lf 126457663258818)) (node (lf 1099008066820260036) (lf 693629116385280008) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 647199) (lf 1032203) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1116987274044571692) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323533) (lf 1103464382010146836) (lf 130306155323533) (lf 130306155323533)) (node (lf 110620845065368920025317422) (lf 7969669056758351577100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957683957892) (lf 1116991671687872536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 900822184887844922) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257522515988) (lf 1103489671851704356) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130775) (lf 6789149499130388987926) (lf 16712130775) (lf 16712130775))) (node (node (lf 12684861589) (lf 837755296893321244) (lf 12684861589) (lf 12684861589)) (node (lf 69823216705567) (lf 8633995070778330677320) (lf 69823216705567) (lf 69823216705567)) (node (lf 120410684874907) (lf 1103512762938409016) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 8781478932684030279718) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 102816082649251) (lf 125358553464916) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399365) (lf 1130488177992351752) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 8781442887394336833544) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288473613) (lf 1053944576715079738) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 8043735278220454035508) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712335) (lf 1103500665894404116) (lf 1712335) (lf 1712335)) (node (lf 1076488969238724782) (lf 8781559983183671934988) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117659959222418) (lf 117653516058648) (lf 117659959222418) (lf 117659959222418)) (node (lf 9076626847213796245654) (lf 8043744288718243676218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856315822162) (lf 1130507971215212582) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056379) (lf 7969876227838769135638) (lf 2056379) (lf 2056379))) (node (node (lf 10671579287) (lf 8855419025868775440412) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1053952272424058952) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1103500669115629636) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 1071950177185366058) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13422895236) (lf 3506533) (lf 13422895236) (lf 13422895236)) (node (lf 97318390292621) (lf 136354877866086) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 1103500665089097736) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 882780300735184904) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1543675923) (lf 810733698323546136) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 8043618185729653817398) (lf 12550856883) (lf 12550856883)) (node (lf 12396716465226405969936) (lf 1103496267982045206) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132506990543024) (lf 6789149498030877360148) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 50031738724379) (lf 1026937269984591896) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416630964) (lf 109959619084352) (lf 12416630964) (lf 12416630964)) (node (lf 48934106603545) (lf 1130511270018580522) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040497) (lf 882790196339834906) (lf 1040497) (lf 1040497))) (node (node (lf 15235063971) (lf 11543756844) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 8634040113371674230868) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 1130534362313244752) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 7969903268128231079992) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 909834883848290372) (lf 1335429)) (node (lf 1026919682161262724) (lf 136351925076026) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 9150666042126304673878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15504007363) (lf 7231790284410349322248) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 3408249) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 8043699245025388494892) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104516) (lf 1103489670241091596) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906480301) (lf 7453151215494289850380) (lf 15906480301) (lf 15906480301))) (node (node (lf 83418980840614172431630340) (lf 16107044888) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759956) (lf 963870384271835190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 1130525562596212762) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 7969930269934786052116) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107357) (lf 119855223881792) (lf 12685107357) (lf 12685107357)) (node (lf 1117012018962530504) (lf 1130534360165761072) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178765) (lf 7969903257133114802212) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 8781623070961850581072) (lf 4630618117)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1080990362862747750) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 738665112659066888) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302673) (lf 94567328645164) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 9150422829054728552500) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 1103473178103300116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090855) (lf 738667311682322444) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 47832447000599) (lf 900819985864507416) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 1053944574500143162) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 1130517866685792292) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577650871) (lf 7453250300183650320406) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 900805692213428252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 9150539933640156676168) (lf 105015911309487) (lf 105015911309487)) (node (lf 9224362949183415074970) (lf 1130514569895690302) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 792726999885283370) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 8633859947400709554314) (lf 125358687682646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 1130496974085505032) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642341) (lf 7969822176946659196936) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 136348770959424) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 9150566944242804670516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14966972619) (lf 137998642249748) (lf 14966972619) (lf 14966972619)) (node (lf 7584210993) (lf 972854492306014220) (lf 7584210993) (lf 7584210993))) (node (node (lf 31337759301653) (lf 8456241176) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 981886981804605498) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967054551) (lf 1130517866820010022) (lf 14967054551) (lf 14967054551)) (node (lf 2007277) (lf 936831192845123606) (lf 2007277) (lf 2007277))) (node (node (lf 14966579351) (lf 1080949680932519964) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 9150539935839179931724) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451359) (lf 1103512763743715396) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178789) (lf 855780693203468336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 221195) (lf 3342697) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 136355548954736) (lf 130303739125925) (lf 130303739125925)) (node (lf 113813212455107) (lf 137997836943368) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411765419) (lf 909801898499457032) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10403094675) (lf 1053928081825431576) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 837769594705231926) (lf 12550824083) (lf 12550824083)) (node (lf 14027448521) (lf 1130525562327777302) (lf 14027448521) (lf 14027448521)) (node (lf 1666396739890462770) (lf 7969786154746709934100) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85232590957989897477251082) (lf 116556688949272) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16644513972) (lf 1117004865827602496) (lf 16644513972) (lf 16644513972)) (node (lf 66526426865737) (lf 1130522265135022122) (lf 66526426865737) (lf 66526426865737)) (node (lf 925761) (lf 8191327230915257237530) (lf 925761) (lf 925761))) (node (node (lf 12013887651) (lf 136351522422836) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 8855419056655101018196) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1827037) (lf 134705073422430) (lf 1827037) (lf 1827037)) (node (lf 3522861) (lf 8781587028970692018232) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 882809987549134910) (lf 548869)) (node (lf 10773132750418740527108) (lf 112162400469046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 9150639019429028773972) (lf 125908377182403) (lf 125908377182403)) (node (lf 1810649) (lf 5460866824533992112136) (lf 1810649) (lf 1810649))) (node (node (lf 1400971) (lf 3539307) (lf 1400971) (lf 1400971)) (node (lf 103915460010125) (lf 9150404810258172526636) (lf 103915460010125) (lf 103915460010125)) (node (lf 129207314784459) (lf 1103466580496564236) (lf 129207314784459) (lf 129207314784459)) (node (lf 9224435015574619766954) (lf 999873891047030792) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 14161207443) (lf 12214255640) (lf 14161207443) (lf 14161207443)) (node (lf 1387137825643986964) (lf 981884780365217846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16174948557) (lf 1130493676758532122) (lf 16174948557) (lf 16174948557)) (node (lf 2007219) (lf 7969822183543728963604) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 1053962166686400536) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559979) (lf 1080980466318344256) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601361141784) (lf 1103483075587145776) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3260675) (lf 765702103586127908) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3195205) (lf 8191327254005001420868) (lf 1335443)) (node (lf 10846928735012479320070) (lf 14630469696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503794371) (lf 8855491117547673960538) (lf 15503794371) (lf 15503794371)) (node (lf 1876069) (lf 7010438362724686807048) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 9150548925446248644652) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 1103500665357533196) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929871) (lf 8781316788803793485836) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670533) (lf 1116987273641295896) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930775) (lf 9150611981338590085174) (lf 34638441930775) (lf 34638441930775)) (node (lf 14430134467) (lf 1103475378200330276) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 7010456384819777716246) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 6715425576528734748700) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244535) (lf 126452293746752) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 1130514569493037112) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 7010591501604692099110) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 1071975465952804952) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 116561923440716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 1117024657439916144) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 7231889363602151653384) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695883) (lf 918834388870463542) (lf 1695883) (lf 1695883)) (node (lf 35737416605713) (lf 1053941275965259828) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465227) (lf 1103483073708097556) (lf 5436465227) (lf 5436465227)) (node (lf 131407411994831) (lf 792710507210866700) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279848181766) (lf 954865381221548056) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 900822188511789114) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1103512761596231716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775325369) (lf 8191183113528157863958) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 4228112407) (lf 85770363207708) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 9150566955237920948296) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832853149) (lf 134702925938750) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7969849217236121141290) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 14630764634) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211803272) (lf 1103486371437723656) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13282196222757368004680) (lf 7969849198544423469064) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1187977) (lf 1053962168901124186) (lf 1187977) (lf 1187977)) (node (lf 3691421747) (lf 1053941277307781172) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1130494776001740822) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 7969669061156398088212) (lf 7583965233) (lf 7583965233))) (node (node (lf 31337759285257) (lf 1080973869248479256) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 1080966173606936634) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577716439) (lf 137999850209318) (lf 16577716439) (lf 16577716439)) (node (lf 1810621) (lf 7969786158045244817434) (lf 1810621) (lf 1810621))) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 9150611993433217990732) (lf 1859779) (lf 1859779)) (node (lf 12913288357382309134366) (lf 134703731245130) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211559) (lf 936845486496284720) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286731) (lf 3522869) (lf 7969930293024530235454) (lf 286731)) (node (lf 99517413499013) (lf 136351656640566) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 1117009264277127252) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 7231754255613330292744) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707655931444491223180) (lf 8043618180232095678508) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634058123378647646346) (lf 1103475376589717516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15906726093) (lf 6051198665889813790732) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 13690830872) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 7527172402059630149686) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 1103483074110750746) (lf 14027399313) (lf 14027399313)) (node (lf 2023603) (lf 8781505944386189901844) (lf 2023603) (lf 2023603))) (node (node (lf 102815008776339) (lf 1117021358502264856) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029098) (lf 1053959967663112256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564384969) (lf 1130514568956166192) (lf 14564384969) (lf 14564384969)) (node (lf 3350935) (lf 7453313358275015016484) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3457353) (lf 1071964470836527172) (lf 1089541)) (node (lf 127005875298467) (lf 16107044928) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909059) (lf 1117012562812010586) (lf 15503909059) (lf 15503909059)) (node (lf 1603336999258325028) (lf 7231817306008113594376) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647185) (lf 12483387450) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 9150638997438796218412) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 137998105378828) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076833871) (lf 7231799293808627335180) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 954848892909928580) (lf 900818886352863256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 1053942376819408950) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1103483074781839396) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 6493992586751244533782) (lf 7986798647) (lf 7986798647))) (node (node (lf 86322065875085) (lf 810733703289798684) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956063) (lf 1117024657037197376) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066955) (lf 1103503966845255736) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7969822193439333613606) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431523) (lf 136353133035596) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729796874249) (lf 1130484879457419272) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 7010555456314998652936) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927837191354318986) (lf 102263910039610) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11216124826914795126800) (lf 9150485879449511854132) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731147) (lf 1130514567077117972) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 828739304229896204) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782210711) (lf 109955995140120) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 8043735281518988918842) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834291348) (lf 1130500274633703462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905573990584) (lf 8781505945485701529622) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302679) (lf 8634031075386093895708) (lf 1302679) (lf 1302679)) (node (lf 4362592305) (lf 8855473093253559795784) (lf 4362592305) (lf 4362592305)) (node (lf 14832804045) (lf 1103492972534120516) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 8191327239711350259754) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9664798852) (lf 3391845) (lf 9664798852) (lf 9664798852)) (node (lf 1351106279510458404) (lf 136354743648356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 58829979623499) (lf 1130514566271811592) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076604459) (lf 7674728314962298044424) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1712273) (lf 131949851967495) (lf 1712273) (lf 1712273)) (node (lf 12550840499) (lf 7379535399074901999670) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 1130507970141470742) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507124990128) (lf 6272631656766815633428) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1269787) (lf 1080976068271767576) (lf 1269787) (lf 1269787)) (node (lf 66524816023577) (lf 963880277192015936) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777753) (lf 1103483075184492586) (lf 1777753) (lf 1777753)) (node (lf 8523604031) (lf 8191210137324945391642) (lf 8523604031) (lf 8523604031))) (node (node (lf 11208532131) (lf 128654404042796) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1080976069211586636) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 1130525566220091472) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 855785091249979448) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 8781623061066245931070) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 119859250413626) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 9150611998930776129622) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789635) (lf 5534689829625983565832) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 1116987273641459756) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1103483073171226636) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 6789068428839538032652) (lf 16175177901) (lf 16175177901))) (node (node (lf 46732801187861) (lf 15301640216) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 918834387998048310) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 1130514567479771162) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 882786897804951572) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 136347898544152) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227823600260169882) (lf 1053962166686400576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16711885013) (lf 1130522265537675312) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 8781478931584518651940) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3260747) (lf 972888577166475338) (lf 4630585349)) (node (lf 126456052375714) (lf 116561655005256) (lf 126456052375714) (lf 126456052375714)) (node (lf 126458200129730) (lf 1117018060370149476) (lf 126458200129730) (lf 126458200129730)) (node (lf 1099008066820260004) (lf 6272631650169745866760) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647215) (lf 1138814) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7822239241346715402292) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 1130485979774369812) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332567638062) (lf 7969687071156861091852) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954862087519248516) (lf 98964502642712) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091751) (lf 918836583665762362) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544182333624451366932) (lf 1103492970386636836) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 7969741119849947774998) (lf 16712130743) (lf 16712130743))) (node (node (lf 14832345237) (lf 7822257242551085383708) (lf 14832345237) (lf 14832345237)) (node (lf 96114251527134608856825886) (lf 8855355999663247949896) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224371956933029675210) (lf 1130534360702631992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 7674728331454972461094) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3342681) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 129205167055019) (lf 126458065109076) (lf 129205167055019) (lf 129205167055019)) (node (lf 14564270277) (lf 1103472077786349576) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642343) (lf 7010591485112017682440) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 1080966172666970119) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 9150539922645040398388) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966989007) (lf 1103503964429336596) (lf 14966989007) (lf 14966989007)) (node (lf 1974385) (lf 7969930265536739541004) (lf 1974385) (lf 1974385))) (node (node (lf 117659959279767) (lf 119852807749656) (lf 117659959279767) (lf 117659959279767)) (node (lf 9076653869361651826838) (lf 963872583295090746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 1103489671985922086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056429) (lf 882787997316579350) (lf 2056429) (lf 2056429))) (node (node (lf 12819095707) (lf 9150566931048665137180) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 1080973870188331080) (lf 5570650179) (lf 5570650179)) (node (lf 52232909938767) (lf 1103503967650562116) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440925) (lf 7453313364872084783152) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13422952585) (lf 3539301) (lf 13422952585) (lf 13422952585)) (node (lf 130304007577771) (lf 15436071014) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 1130522262853320712) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307900137643) (lf 8781532959386884407304) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1812111379) (lf 819740897712504856) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 8633913996089433210934) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 1130517865746268182) (lf 114912858317001) (lf 114912858317001)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 1053958868151468056) (lf 50031738740763) (lf 50031738740763)) (node (lf 136351858475188) (lf 963882476215304256) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426882121) (lf 1130514568553513002) (lf 66526426882121) (lf 66526426882121)) (node (lf 1040449) (lf 7969903251635556663322) (lf 1040449) (lf 1040449))) (node (node (lf 11476983971) (lf 100067638165556) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 8855401042256591503444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 1130525566756962392) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260715) (lf 7969930289725995352120) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 7969930296323065118788) (lf 1597573)) (node (lf 8412526040113556504708) (lf 12483280954) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1080981566769725526) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007331) (lf 7674512142180183867400) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082885) (lf 1103492968776024076) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855504637150434525356) (lf 7674512144379207122956) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516339626131) (lf 16643981336) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8486484158687564480566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14698586323) (lf 137999044902938) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 936830093333495828) (lf 2040053) (lf 2040053))) (node (node (lf 1286173) (lf 10469507100) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 1080989262411497536) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1103486374658949176) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7969930278730879074340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 999913473465630800) (lf 4630683653)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 1117019159881777254) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 6789149491433807593480) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 98964502642699) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 837768495193604148) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 1130494775867523092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090831) (lf 6789149493632830849036) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47832447049751) (lf 954863182198259736) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 1080966172667019322) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 1103500666968145956) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 792716004769005590) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 954848888547180572) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 954873080621727816) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956382669815962) (lf 1130517868430622782) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 7453313361573549899818) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810634) (lf 136353804124246) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270217) (lf 1103478674856214536) (lf 14564270217) (lf 14564270217)) (node (lf 62129454227529) (lf 8191183105831576469512) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731940489) (lf 9329164352) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 981883683269722164) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16040714443) (lf 1130534358286712852) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 8781623033578455236620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346069) (lf 918844280247222296) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 8634112156672061128762) (lf 31339772813337) (lf 31339772813337)) (node (lf 16577667287) (lf 1103500667102363686) (lf 16577667287) (lf 16577667287)) (node (lf 2007261) (lf 972859989864153110) (lf 2007261) (lf 2007261))) (node (node (lf 14966841503) (lf 1116978477951549468) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 954875279644983372) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 1130534361507938372) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 8781505959779352690736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 352267) (lf 3359083) (lf 352267) (lf 352267)) (node (lf 103915460059277) (lf 16107159664) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 1130534357481406472) (lf 120410416455883) (lf 120410416455883)) (node (lf 129207851638955) (lf 7969930263337716285448) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 12013707411) (lf 1116978477548142616) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 900819985864589366) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 134700241584150) (lf 16174948559) (lf 16174948559)) (node (lf 2023669) (lf 792714905257377812) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957988797898440714) (lf 1026938369496236056) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 112158642372672) (lf 1531963) (lf 1531963)) (node (lf 48933972287513) (lf 1130525563669954602) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 972862188887408666) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 12080627764) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853827) (lf 9150566961834990714964) (lf 117111478853827) (lf 117111478853827)) (node (lf 14967054545) (lf 138003608305758) (lf 14967054545) (lf 14967054545)) (node (lf 3178801) (lf 972878681561825336) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p39224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a94490517d8f8245ee44d87ac900b1ebc850814085a31ec4168878d8f1a20128bcd1791a3a072467051798382071467e517780fa01fc685517581ba03646395173857644ca8b8cd0d038233aa8b7cd0b038233a2882c083036644128b6c8a10f7945ae0329109817244243c8516985760cdc11947cf911a1f3a8b3c1d1019d27b63a889ef13ea1ab44f6516588aa107a8b1c755066e0f0a875c2b7078d05fe0bf91511b3905fe875817f0eb61d5c161828d22c30adc899515d853601743aa80b90f5a1e141e187e922b70c9411350eb83a243aa89ad1350fc9441e883910d1bea440c11051578382050289fc2bb06a943ae875832522ae05fc1418d9d22b631fc06c805904f6361414c913f0eaa0f1c0f282bb036635a466f911100661f943bf879122ba01946db815b0672340a8afc1a9228d457606c80590f2207940d98cdf0066059c032515ba2ae013489f806ea2b322843f2515782fe45568a8911ea297228c3e5511f8eb61d5c3aa875105220a5404382b7223d44fe3aa912f817a02fc1e35125852a447e0f8826282ff44a46c2911f22a236741348cb301c244a46c291511b3a447c1348cb30106099c6a4804d225e36dc05181b319be06a46909125033e05fa892c04d02ce44fa0bfd11f225236148a88d9d04d232cc04182671a92013405181b319be0a6403f80f7224a05fc681805b0382452c0a087c10f0a1eb405c8987220637ac8a9ce01229b131c891417fa23e44a46c291511b3a09a4659808304ce352402680a3014e05fc4c38deb0b4238042b481d10eaa1d4c2fc9149819a0f1a4c3c7530ea242ba0bfc7530ea205fc8804949817220de3e5878991461eaa0bfcd9d04d232cc0d98cdf01ee124c03f87530ea245246fa84c7129220dc3c487cf02fe08fc4c3494980fe1d543a98479047e25228a4c4930c0612c47008ddf220607148a45125a2a2367488f91251bd603746fa86031c0216848a6515183a21d548a7c2b1078d45363ab87531b3a0b2c3778988a24b074488f91291b0a1d543a9875101120f1c06682b11b3a123413480dd2249452e0e8912f1b6e1d54192832907960aec6b4514987aa05ec23a87cf111a20da8a3c7550ea606660428198a25f44bc8995145817a0b628a1c0df00dd45060eb90f4a25f1d5489783c2a27703ec0a8512f817e03148948d85223e0ac46ce82671a9209a4659804d01460aec6b480c9225e0c9419c8d03009a085c01390f5036644ea89fc06f18fd44f63e1888d0fd544ee69080f90382017466f908318fe056c01980d92273050403291378f7a44d64508790a25f44bc899c755226307441e3512fa1d60ce4681911f225236143aa8751017e0ac46ce826704d235246598317009a337c0378c7f02b6242411f891aa25b228c3db512b808e01ba894c7550ea2445e0439116a24f129424651259bea129465951238c0637d284bc089212d44863c687eca23f27d43bb89e2a23b010c037511b8672054288cc7ed01721e343d8510f8eaa1d4c8875117856e097a110c6031c01086610c801d044144563aa83390785444e042910ea22307b4113510f82060672886c2cd221702e43ff910991421ea2883c7530ea2037416687ff0efe1ea405c84c72201441602580a2a2071d4c3a884cd220342bc6f550ff8eaa02f405f83caa1fb0aec87dc1ef046543e615d90f783de08d287ac7550ea643ce042819ca1e313842fc50ef8e261c2421a843709c215b2876c4e10c1943ae3aa83c2878b1c44384864e87870f1406483c2a1d31d543a882bf0daa439e06583c6a1cb1c8c20485cf0a8d438e0fc81fb0e39438638f85990e91437e0ba81a2a1bb1c94176831ca1b707cc01650d9809a086a408c8a71021435e28c8534866304f41984897912e1bf286ac7d71093227c424474b8e3e1d2a869c1d30bf1217628386ec903321744358818a1a3211c42cc8a710b1433e07682d8a19b1c7c3a450cb8aaa43264238851914e2142863c75507220e4c17d825ca18b430438e50c38fae202644f8808a183009c0148624a17f0adc12d50bd856a097285dc5170a6542e600d8029083942de1c890a7010e07c415b825ca16b07c413c825aa16715a42b1810ca16303a4037506f87c641ba857c08909b60f8c24850ad81f604b2855c2cf21531f9445087fe872b1d541cd8394a14f1d541ca50a5886a1ce421950a381ce01c2850c88d0f85427e1cc82ef06354276063802c83e707cc0fa871ca137136c219509981121d4463c909789ba124284ac7490e661cd421d509381de1194038509181ce073c0f2508f8dda1bd4159908d89ca033a845c1010a5942262e584bea10f1c2c38b856ca10b131c278508381ce01ba231c0e708c601c2840c60320d541fe07d812ea0fb172c261507b95320e6c5a15079952e0e6c5a0474f8b361d3a83bc71f0e9d41d63a8875516c941ce07682e0a0e3228441e506f8112136c244506d8c121da22fdc5fb0ed141ae63785a118f141a62b6873920cd418604483dd20c1419e26a845520cb0f6c21a506389aa117421a446181d611840385061893e134c244505f89aa1174219505d842a0834016505b8d3a1c4c38290598ba60e8c3b450578ba61da244ec1f704b521be44e88a510dd41562e58768a0a711bc2d450518c964122827c4fd0a1e033a826c10b032d412e2908523005941260fb82b50475) (ReplayFast.packedGroup 6 0x1d5459283ab15e949d605c83b924e71ebc938c88d103949be92d8c84a4db1d4c3a884cd215e33ca935cd89065a33aa934d1810f99499e5848b3ca4cb1ec412087f990ce1fe2931c2b30da949869308d20a49307c4924526187023612414c89b1051497e0f88290a4bb0ab46a5525b81061d443aa827504bd49668d580b8a4af013413d925583e2085a929c7ab017120de1c080b9106e05e2838c0b909e641c43d4525185661bb2927c7b7023149366b683811b11492e04389cea4931d443aa808704e209828b4c1ef22d1491e3b98c34a48b0164069809100ce490e8ed87a0a48303e40a0523f8702090287ac0ed21e948f63aa923783ae453a87ac1cd21ea009c88780850e2a1c248a8923706b148ee03f8240a46f0abc17080cf046a1b0c3ab9236a47305a40b18cb6a46f13543765235855e0b62919c75b0eae1d443aa8295052648c61568262958f2b9c3bb8ac6939f1d443aa89cea45f211441087a6a45b1fe43d2c8670f4948ae18b837c975b1dd45d651b98106038c14191b8a4534544686478f8f1e211203ac04900e9489e8d39142939f07dc15a826291fb23f40888115139d23f64bb811711f948961578232a44722343d75221817a461a90fc0fb243b073c0a8521b8dd21b4290cd1810fe928b63a88a2d14f5485e3d880b8a42b34448878cee945b1ddc5165213808a420a908c2e90605483e1748382a41b03a48c351a384c635c2584c7510eaa2c24906907496c71b7c5b14b2f80ba1d443aa9111044e468c6854b098ea22c241d383b317592c263a88b2f07562c22621c77d188548361d68af69003091c3fa87f31136228c3f48801222246841d6863f24170b4c36b86caa41336f42678dcca40b02143a887552409481e0eb83caa40b098412f8027019243d2901c1e704c14806224803700d147fe0e6915ea3fb1dec622510f83aa443a8fcc0850ea61d548fc51fb810a1d4c3aa80310066326c66591f981fa06bc0cd510581c244123dbc7b711461e4a4f6d1e302fe45cc4f651f79a1619bc68b506ba0d631522eec1770bba34728fac7570ea2180c27291eaa3e7136406751f1899a474a8f7c0fd228147ae37a86d0a237076c88d51e3857e44ca8f0c01b2105473e84191a701ce0792694c6a5215e46b23c1c2c30f051e2605c87890fe51fc645087f0991734a46458c90a2c310f4279515d8ea61d448578d76a22b07b48ae4783a2c21e0c0bf5081810e0adc3aa875104c6079c8ae4783a3c2445414f87550ea61d440e89133017e031406682b707860794192819f239e1e0c88f80a122be12348f591e301b245d462e8c55210247b63378a62a3d731bc06c91e2a39f132c26784d1130e463e6f086031bc91e0e3a98751215e1d541e1832522660adc02e829f0f0631bc6bb80d900fe02e48bd91108f0b226c3f44783833e1d541e1832522660adc06681d1222a017414f878522be1e0c33791e30ea61d4406c917518aa4204531478399d2463c8e787828f0b02040cf81d100ba0a7c8f280b90f5a1e143e087e923d633a48c78783034e47a28f5c05d053e44428f4cce9198231748f3c15b0281479606c80d51895478e8bb805d01721eb43c287e9222233a48c787831aed27b638887090c9e27b2694c26d04d234a28f0c1d101ce079403791a7003643d28edc89b0f29475e3a98751215e31ba8e6c05d2399458688a9160a2ff19bc6ac5161a2e645fc8b08d4aa2ff45cc8bf8ce6a3a742bc6ac517f80fe45cc8e9817f053e1d540e89133017e03341e1832523ae476c8bf91dd23bf132c2688d5d0c06358a8bfc757038207246848d63228e069c3018601197e1bc46b0815f22fd477602d80b922fa05228edc7530ea215442fc8d63215e35643378a6323b3176453d51d781b2035462d911d1919474e07980f923a5475606e80b8902b229c40a51d3a28234228e8cbab0ee62eb23c1c0810ea645bc68580b90f561eb43c187850f961f040bd81490b4215442fc8d7ea39f44a406880dd01b203546bd8c5d1922010c03880830a02029a8c4c7f323120b3a608c5531821322e1338c8a96571d445978b2b0d522ca28e6c03300c9472e451879ea217442c16751c9864a44428e3c5610c19471606e86031ab9470e8ce8deea383467465551bf8ed630aa8dec6a90d4630aa8ddc0e52373013405151b3810246cc02e81db233a35fc3aa81c501721eb43c283c30fd20c9411551b381a2037406c80d51af631748d98c90a1ff0994040805d0eaa1eac3d687830f0a1f2c41987e9045608a41928011002a43fc1e5817b08ea03140cf8493011e02a464851b780fe01740f691a104861f9c8dac8a30fe546ce02191b188ba01c28bdd17b0fd146be02e91a0a33b13848ce51ad9ab231bc8d080d9215546ae3d488a10f3946a604180430145469e3ad8759008601140de512789a6449a3c7c0b90f1e1eca8d2c7ad0171468e0f38262a34307b4114512781061d4c3a89126a33f06cc0f2519d8ea646528cdc02704c5466615b8262a32f1d5419283c2a32b15a42fc51938ea61d442679191a15e363a887c085221d463e07980f92282342a8c6d0af1a2d44ae073912a8eff016c06c816101721ea43d6877f0f0a1e443e0918b80ca000c0a042d185a202e28c4c8a31001461e022806ea30b011485151838112134c0674805900a02e28c0c89b0f8145fe3a8891b123a)) (q (ReplayFast.packedGroup 6 0x228c44687cb0fe620cc43192750ea21d4c85792cb25a24b3c07c818107024b566e292d387ae36f2968cd031b9a03e41c08180a59f33bc67992cda4e64a8a941c77125054b2e6b88d7f255a3612964c7b301714b0e0e6832b249645dc0df80cb019201643a9875103a2074c95c92bd256e4a1c05c87af0f622234433881d111e4b0c85792c507021db46f28771076e0eec192877d047218fc35c476d87021d443aa876ca58f33f42d08cf2a58b38042d09100a5870cac06480cb24e94b0668184cf19e54afe925927525754af695e82a3054a49d46e652bda49635c493a927ea57745742678d84a56749fc9595287819603243a9875124ea440c9438822a2031d4c3a89100a5731d4c3a88dc5215e16846de52b7a2ba16846bf52b58cde36f2959cd71054a3732958c77107754abe14982d8a55b1dc42f252ab817a032416c52a78656492c0e692a5945a47dc69052a38cde11ea93fc2a324fd4a5e1928232a52b0a8c838528da3b621023b6c66f0eda2d9293ac751250949ce1518381002600540c08473048d49be1338a92a4db1ddc61551bf84ce35c28c6c7a9017144668938dbca20f4a2414e8d708657073c19550a981961d4406486d10ea61ba46f78d1fa15e131c6f24d01a2ee342c597c1ed0fc9281e3a98751099a46324d8c7530ea2133493d4895912a0aa41558d54912b35a41538dcc904742bc6f243d18f220f423d2c7710b4217923c5c66f16b10cbe1c0866f0b422d62195c1d3065607340df80c900b233846738cfd00fa0cbc936878b19d21e9468182a910461f9406c80d324de33aa411c6411a011e9619581cd19c2074c67e80cb0ea20324673926d065e01f40df80590daa1b4431f87a50fca0a9c8998cee8fcb4464114478b8656074c67e926d19ce0cbc0e68ce100fa06fc06580c900b21d44150878b1a061b54368863f04521fb443387b101721e9606c80db19d61ba467b478b8656074c67e81cd19c21d4c3a8898719e616841ebc66f237d0cbe06480c30ea21d540f381ed04c633a2195c7150e1204e494a832b07ae0e941ac832f0f150ee60df87ed0fd2219c44d87c5103605241dc85d9160d1e2e19687e5054e074c41187551b322c1c3d28aec865f4a5419583d7065a04e438a8709074a0d643f282a700b20364197878b03a6380403e82a70eaa22546bf8381140122560df80cb0192030c3a987510eaa098c12f802b04ca124488684cf1bc91e2e02c82a7065a036419787e500fa07340df80c901861e2c44a877109a249d2452d273017122563a88755220e4984132825e865f032c06487510daa1b4431f86d7065e08aa3f2c2a7039a06fc06580c901861d4494e8b2f0fda1f943f488671142226c3d887990ffe206c1dc87711a421b4436b88951a1a0364169489581961d4406486d1039a06fc02c86e91a32347c06d84c9089e02e4000806890471e2c583817503c226c23c5c7530eaa4a5c57a43d7839a4a9c68880c903a64a9419583d687b319bc6b843d78ea61d448578dbd0b42289a197d0a905a50cae0e680c92546074c19591331a210cae064813925464a9494a80cb01861d643a987150e121d5c3a88755254e0d64503832b05360a84154926b1ae23734131925b0da200ac64d86e9092236fc25f8dbd092e1684525432ba34603e403e81bf019601643a98751065636fc06d84c901721ea43d587ad1142228c44d87910f021f2c41987e9045218fc8578dbd0b4205ec0cf832f07a6001c1e8c435087a01a2197c0bd0186016400b8475005e00c424980a519350cae5038329065e0cac8d180f900b20f5c11487ed10ce261c6de84cd0b420f421ebc0cb01921d4431f86d51b9a19046e443d180fa06fc02c87b10f161f4405c817b01b2067c94683d1002e208c1eb83d9114a225437e4a07a34601f40df80590ea61d4450382270fda219c3d887c52482058c6e190af1b7a133405c80db2553182c6df4a078196032406187590ea61d5c3a8875505360a841548d891ae23734131925b0da200ac64d86e9092236fc25f8dbd092e281a953c0c922654a968998dc4a5474a5409c87150e120e94196835925411e9603e82a70192030c02c87510eaa0e040ba8d7f04c6097c92d81e704ca32ac11380d3006202443d287eca5431d54508929f8756280294ec1d31a394a6e44d87e9044d4a663058d18a52f03e403e85d5027206fc38487550e262bf42ed85d923ba2bcc2b6858f1272018c57752958272073406487530e2a1c243a88d092266074c1ac8d551ac64a5c94a92778ea61d5493b83a7075a2d7294bc1d31ac6032409c91331aaa1c543848359039a342406580c30ea61d443aa92971a96098c01584911ab21684583c7530eaa2c1c5ce83b316754a5e0e98d63019244cc6aa81cd1a121d4c3a8875507022cec94ac5a123a54a4e02c803500c94a468ed8802a51f4424036528d817a030c0178031006e326c9468dbaa347032406187510eaa079c0f691a2a51b12c4052528b9b0a49246a4528985460a646c45287819603243a884cf1c024a1632586d4a50719bc6f251f9806200cc64691f9197d4a0602c80370892019a8f8c7530ea247c293fc2ab1b0949f66de83271b4d49ee8578dbca4f302f406487710d721b5c170513980b2462c43387ed044e00440029138a31701643cc87c52315440e2689102a2f745ec11552778ea6) (q (ReplayFast.packedGroup 6 0x25c6f59103038a01f402c8b2f07a235dc1528b4581721ebc446881d168930463788d8f0dbe2d9a5a2c32b0eaa4b6c15281c50eaa0e043b888d9076e033c07683cf1b1d0f4602c87510eaa021c4e782631ab200ac0f381f1055234e405c80350f521f94450863f07a12cbe2d08de101b6025c1958755018220046bb8b2f078e4ae2597c5a11bd637843ab83810ee21bb43aa8b670dbe0b846c748af87020714152877107760c942d087591ab20cb496391c702ad200606380970b4237ac88181c500fa0cac02c87510eaa273c1318d59004e079c15480b90f5a226c3f48227064a05441e592c7065a36f204bc7530ea242bc04b4795a3b61fd204bc795223201f402c87511bca025c26c88af052e0acc15e82bf057236646b18dc51afe03640f681c3165e11c44009074965f016405c87e50f5218fc45090670f2237649008dfe915f025c26c911906561d5407788af019d025e3ca8de500fa01643a88def01b6131c04b80cd052e0acc15e82bf057236646b18dc51afe07b40e192de933b4b643d441718ffe4aa204bc7951bca37bc263832b0eaa138c04b8d7f02e2070c96e41718ea21b5431f87951bca131c06d807d00b249d46b182a1165d025e3a886d10dae1e546f780db223201f419580590eb61d5c3aa8087139e097c1318d6304ca07c406782d71b320a5414d910b012e05c44ce48bb80b21d443aa89cf04c6358c0f882a7168a350a3cac8bb057e4ae460888bb0b42071488c807d0ea61d448578794a5c703640698c948f2b0ae415e82b3052e033402c8d771b1e356406c92e30dae1b146f490671ba200dc22480690f2a226c40192a8a5c707b43a887550d9618fc11487e50fd2176c44d8b670fea206c12082c9076d304645d82bf257222ec15e82b3052e03342d081c500fa1d4c3a88c11215e4b8a430c86101714b8e02c87511bc2363c6ac80db099207b496fc0b90fca1ea431f92d991421b2c3ff86d725530f3c1694c1191760ae496c48bb8b420cac3a887551176304426c86d125524b6a608c32b0eb21d4c3ab875109c61b4496f8089091a304424852df8ea2138c36888bb0b4236f48a887570de94b6e1e38dbca5b316848ae4c1187ba4b6c06748bb8b424464195875b0eae1d443aa8c1109b21b4437492a7255235dc6c780ef019e020c650829104d222ea954c7530ea24b62953c75b0eae1d443aa808704be098c06781f1254d304619587590ea61d5c3a88c1105464b7c95452dba5b6130a954c5a1038a01f402c87511bc2036c26480b90f5a226c3f484e30daa18fc93a91a11ab14a1e2a88152982316840e2807d18224a1c8ae4c118ea21d546bb8087139e098c0f38c10a23305dc88c92e3057e4aa46e252e386561d5495492dd878e371295ac6d705a544660ba817700fa016495a92dd09ce4b8c14b82b3057e0ae488c8d7113623624069803104d2496404852e3a5ba136419587530ea21b4497192d981124b6424652e3a56a16848998dbca5bb4ad496e82bf25714b763ab875125c602243a984df091a1d6424883dd25ba130a972c26713d94b8e95a85a123c636f2954c07d06561d6c3ab87510eaa0e046bf8087139e0ae412f928704c6358c6f281e703e20a9c97192a91bdd4b8e02c875101b6131c3f2863f09c61b52970c2bf078d4b7e04484df091a124406783dd01c2130a96ec32b0da2033c96dc0e30de94b6628580cea5af038406752cba2a2363a95ac5a102ee01f4195875b0eae1d443aa8381256e021c4e782b904be098c0f381f1250e3044954c4d50da2033c37492a781ca0a52943c755010e1d4415c826300561d4c26f8490982301643a88de11ab2138c06d84c9054e2f2636a8b558c7e1f925a2c0b9006a21863d691db00d10cae3a880c90196073494380d901a6036c1958d0d19123464893921b254d0cae19580cb01921d4c3a8875503a2074c4c392cb24ea21845a28dc51bca38041c0878a968b2184965898703a21d4c3a8875517922d645ae8b450ee24ad25a2d2cb0eaa1d4c5e480c901960cac94380db24ea073c6818df5168a2d542a9860b1bf52d160df81cd0656492c8bb92cb039e074443080c901964a1c06d927525a21f3444d87c11a0603e46fa81d300b21d4c38487550e2615442b6814308b6018c5a24bc990c20324065832b24ea4b2c4c381d303a2073c3a987090ea21c4c1c08cef1b9a36f43378bc90ada30446e14bc983a24a1c06d886107024aa2430c0c901960cac94380db24ea4b2c0e981d1039e492c3a98d7119d235fc6c28d7b0ee2218460a85531afa116c5e4843307b635d42248d8290c30324065832b250e036c93a924b1b0a07446b881d31afe1dc40e78ce901f235ec96580af037e01643a987090e2615442b685e908b621845e4889b00c61f040a152cba50e034c06d80cb130e074c0e881cf0656492c06487090eaa1c4c95c92b725960e0493a92c525ae37943b892d90ada378c2a98b56a5b34a1c06d898725ae182c6f052d783a60324065832b250e034c06d9275258a492c95b81d125720e040e792cb0ea21d542d0866f25ae37dc0b1894aa5af4a1c06d81d30c1637ba88ccdc51b7e326c2d09118a5974b1c642912719ed4b0e6b686e91af54a1e19580cb01921d4c3a89287215e49d49535287839a0cac9259177037e032c06480592586073c0e881d3257a4a1c05c87ab0f5e) (ReplayFast.packedGroup 6 0x139c3a98751260a4a3c85784c71b794c163ab8751057e47aa947c0970ea60cac97985f9100201f402c919d0aba33bc6e181c102c61134947530389ce1d4c19585f90eb21d5c3a882b3215e4b6436a8083085a454464d84bf1b9236f424b844f11c14c0615e91f4a5ff180c6df52fd81da4bd294dc60325354bee3a9875125f3022424852f389c2025a8e1c29f0552353a400c0970656200406880d901a6036c97892ef07024bcc04184e125ea261c30191c2a5ef0cb43378af6a3870e942ea87150e121d443aa8de123864b6c6ae8359065a4ba457b866f1be94bd615780cea5e7180c65252f18c06364a977c60325db32942368d7aa5bf36142368cb290031d4c3a890af100137b63ab875109ce132c8808de3857a47aa6b0c44309d9252e04487530ea212441ee848d0eae0abc6a180cf01c641f2400c8010386025c195875325be13142fc894b233a15746798de302c637b49548deb099635826f6ccf305462d7c6ac494b812e200496f8381098e11c43a9832b098a17e42ea832b0ea21d542ae860312964b6c0b18deca5d7141c37a52e985664b6296fc8010546070c04b807d065601643a980b90f5a226c3e092df0eda46742708cf30bf203e42a8855d0286058c6f152df90020a8c03e81c300b202e43d6889b0f82025c195875309c217e42a8914d25d22c2496f8171233a33ca974c2bd25ce47d28a6c753065613842fc855100b245342ae80f90286058c6fd52e7855e49d296fc753012e0cac27085f90aa22004151807d0386016405c87ad11361f043d588a30fe61ea4450883d070217543a88b0903da091c2378171229a471c36586d7210a4b7630192dba38633da8e3c05916a945368ce8d0282e3070c03e8170979301643a88bc8a1df135c2728df490031d4c3a890af012e453440084cb099e35863018de09003453415581c3012e01f419580590ea602e43d6889b0f822004925919d09c233a42fc80f90aa215740a181631af920068a6809725864b6c04b81c3055601f402c80b90f5a226c3e0880116130cac02c8753233a138467385f901f215442ae814302c63582400c0870556016405c87ad11361f043d488a10ffe0e9419587530e2a1c243a8875525ba03342fc8551233a15741ac926b21de098413282cd059e2c2435186a5100143be3d6889b0fd21ea4450879100b200ac0f381f10452089c31f832d21de339421e91c6a4d701649358d9719d6058c0a352dd810e0cac3ad87570ea21d5412f826303e20a5427092d6a5b7021c04b832b055a4b6627092cb81da033a961c2ab00fa070c19587531a96467427092c319d1453604b925b1bd645346c28087139e35a41d28895038601f41958753233a138468192c38bf203e4196855123b94a2e3d6889b0fd2361404389cf1ad20e9444a832b00b21d443aa928b055a07a41318227004e0c9419681511a05496e272925b25530af493a525b8ea60cac27285f903860edc50c919d0aba17746a58d7d19d237fe0b18b5f865a44e250cc29d054e353a3c0c75309ca17e42a881c300fa46742ee8d4b02e233a22eec7570ea20ae436892a70de90ede3a984e50bf215440e1807d0ea20b0c15986d1233a03b406780871aee352c9618ce9054e131c0b8c0f9065a477204bc7530ea242bc04b83b71c020cac6f2817101a2036406980db1b3232ac6f79151010637142368d7f0cde0e042ee82af0dbb135406745dd9c02358c2ee86411bfd177638887090ea21d543278b5e88db0ab492d4171812e0edc7008de5099e05c46e281731afe19bc23691731ac511b61db81731afe01f40b787510eaa45446cc8a7b222a177450c417386561d548754171812e0edc700817124961db46bf4171812e0edc70084cf00fa070c02c82ab01721eac45187f31ac605c46bf866f070207b41234171876e025c70084cf00fa070c02c82ab017205cc6cc86dd055602e43d488a102e105ce04387ab11461e043d488a10f3a0edc03e80590ea21d54156925b04be098c655826503ce00c41e8809108da05cc00b529ba2a236fa8e3c03500d1446606082e09a8702246a14dcd87ba038c2614d4389a603c40674c1182fe37325a2c6270435207637682e0876f1d443a990af076d0f460188094876f168404b9103038a01f41e88b451aee0edc6de82bb056241d460843b78b422d146bb83d1052e025c6f59103038a01f402c83810ee2350c1578d8f01b202e43d7888d103a0f3c1db4d43812e16846f58771168a35dc1c083d1052e071419587551ab207b46a18325065a4b1c0ab894d02a2158407d8de302d2333a6a1c05907764a6c40d4b45812e440c03e81c507a20a5c02c85a1055a363c06c80c5139e35646f582b71b7a1dc440088af8c8237a2400c0b90f62219c44786dd0d710f4645780970b4237ac88181c500fa0cac02c83d11aee0a944008d431b7a2d1483ac0d92595350e6bb875507021dc446c8b2f81de033a400c4d5115d0f4604b85a11bd6440c0e2807d165e20041e84b2f81b2034c6c7925b194122be04b85a12206071403e832b00b2378406d8b2f052e02e43d7888d103a350c6bb88af1b7a0aec1588c119ab244546c748af8b4237846f587570eaa0e043b888af055e3042457c5a1115e37aa6a1d10300fa07146f080db00b20a5c05c87a911421ffc6f582b7055a36f46c786df25512cbe2d08de101b6)))) (q (q (ReplayFast.packedGroup 6 0x35fc70090af07021e2c6f2519782ee492c04b87530ea2477c8cb8d71182242bc96951dfa2f64b9c0bb5197a2f605dc157924b012e05bc19587530eaa03b406788d311d61dc493048e3892e238a8bdd15122f61384891517b82ee492c27180970ea61d448bd8d71182242bc27092d4a2f705dc92584e3256601f402c80b90f5e223443184e7012e1d4c3ab87510eaa465c956917b07022d645ae86a50dda2d6a8bdc4e11afd448e0e181c51b8905de8a8817687af45ec05c4207854244420bbc177040e0f5c3eed2ff1b890f5e0bb82071b7e03c404b832b0ea61d443ee8bc9182242bc6de83d9019e0ab41eb43d98ea61d4404383d911cd2f263a882b324351f760bb8207076f13546df420782ee025c19587530e2a1c243a882070fba0edc857919d06b24b0489191df065a2c943588b208fbb1d4c3a887dd2206380426788228fbb13143a9875105661b4485786e91bde13346f042078386025c03e832b00b2081c1db889501721eb444d87c11612081c0bb84e10656025c1db88950ea617e42a885d502e24b72103c1c302ee025c03e832b0ea61d5410387dd1792358c6ae8d690ee203c45ae88eb019e0e0492e4bc9838601f402c8177040e1f7444a80b90f5e223443180970ea61d443aa90af17924c0c1c08b5925062d72981c32b26064c1e6f78d7f01e2347a981c1c32517025c9564bc9838601f402c80b90f56228c41987f30f96025c3a987551bea4a2c88080f1070207b4939847511a605f41208493011e067c13280a919651f76195875105661b44374930b1aba35ec15381ed1791081e0e18177012e01f402c87530ea21d5406380cd09c6225405c87a911421e743c887dd09aa37bc6fa877116ba0e046bd92ed2492098c12f80311a7a007401381e704ca4a4c103809105fe04440cf812d19a54bce1c088bb8ede2d720bbc17711764bcc26284cb098e4c0c88052f3917605dc03e832b00b21d4c27085f92606154444a9306a3d7228c41948bb82ee025c19588bb0996131c1db91009177070c0bb809700fa0cac02c87530ea222ec2fc8551076e225405c87ab0f5a228c44d87cb0fe620cc3e0914d161242bc8ce8171259e4b0c0768d1f810e0ab40674b55811212321dbc7530ea21d5415990af25b20edc50dc38111a522ee2708177812e01f402c87530ea205dc65788bb1b8a35540e290af1b7a347c44a8c1101721ea43d588a111461e4441991eb07a6005450d843d16aa10d268fc32b0ea20acc36886d7261637246b8844f05424c3a657c7530ea2132468f48bb82ee32bc44a807d0386016405c87ab11461f2c0e1809700fa4bcc45d838102fa067c195929491771d443a990af0f5e223443187ab114620cc0e1809700fa22ec94552f38f56228c3e581c3012e01f4195801302f6067c94ac0ed03c932be0e1807d065601643a9875105661b4436a90af0dae18fc98592f3252a070c04b807d065601643a98755054e02e43d588a310664c3c2278de91b0611d424b8381195e234c07180cea61f0164838530d80b202e43d488a10f2201a400287e4a5e7070c03e805925e64a566b3844f252a352a985c7510eaa021c12f930985ae033a979c015038601f402c82a70fc905de04b807d00b21d4c3a880c7019a13140bb8dc5038a42bc2718dbd112a304405c87a90f562284451879d106647ac00392f307af0f5c6b852f38ea21d54236825f1936099424b8094a3d74a8c23a8d71092e11b464d4a1b80b2001c0344177898a025c03e80590ea61d443aa81c309c6225405c87ab0f5e228c446883310c642bc8cb817711760e049518b5d0ee2379245dd2ad1bca35fc23a846d092e32aa0bbc059012e138c262807d0386225405c919706561eac45187cb0f5e22344318a1b1176113421e87ad11361fa41e98013002a06041c081770aa210dc31f822d064a0e9c58341778386131406680c70ea21d540b885e919fa35fc6fb82630ac205da8cbc7ab11461fcc3e581c300fa44049459273232d286e0e184c51ac64ab46b448bb8ea21d4c85787af111a218c3d588a31066070c26280971436465c95681c3098a0334063809700fa22ea8cbc7ab114620cc3e581c3098a0304063809700fa440494584750702124c24a849702fa377c659819f009e029245dc8bb1bca4a8c6bf45e98ee217a250dc7ab11461f2c0e180c1012e01f4195801302f6067c0f24801993611b46b84177804e054a04bc097100205dc06c80db25fe4544978417782ee45cc50d417782ee025c2ea919723d64bcc301807d06561d4c3a88d5d1b264b6c85781c11bc2133c88a90811af54bce0bb809710024a6a8f5d1970d4220043a98751261642bc904519782ee025c979880118224a6c50d86032609286e04b880125fe05de979880102ee4aa460884cb143645cc6c4829f2611286e0bb82af22a2200497981772552304426592bd261105de2738753012e0cac97985f90aa220043ab875523d63044265930b22a21bc48e1919d0aba44cc15b91970dbe4c340bb8a1aa61b1b7c265807d00b202e43d487ad1142226c41e87c109e62c2422691151af9465e03e816f22e233ac07c919723b94c2e44a9309812e1d4c19592f30bf21544400807d00b24c1e8ce855d19de370c07c81c102c64a3e05c917d028547ae27392f31002025c3ab875126064a3c14b91eaa51f025c40092f32606) (q (ReplayFast.packedGroup 6 0x34928a6c8bb139e1d443aa8d5d1af636fc15380870572098c12f81c314cb079c132928a9177273c0bb809706561d4c3a88d93117645346ce8a6522e313548ad91ed1ad9456e15b92a6a29b22ec4e781771b2601f419580590ea21d5426c82bf254e0f2c36a8d6d064a18fc93a8d4f0c060a846cc81c507ad22ee4e781771b26025c03e80591b12070c45d8d9d055602e43d587ad1146226c3e587f310661f04532914d24964b346b6514d89aa36246ce81c3012e1d5c6a7926b1b3230963b886ef0ea61d4461587110e1230b4351864f184922ee0bb89cf1b26136495489cf02ee364c26c8d890386025c03e832b00b21d4c3aa8a191a9e02e43d6889b0f821774935924d117636624e7c177012e0cac3a987150e121d443aa84e7139e131426584c7195e44046f69305215e46746de8d5924b60d646798c2787020cb457a4a658ea61d448c849cf89ce05dc04b87530eae474c37889cf02fe309c36f8a64984f05dc8e989cf22e605fc4a5807d02de0cac02c8d4f184e02e40e29171233a3662613c32b00b21d443aa87ad11361fa46138d6d010e0adc13183cb03ce456a613c7510ea642bc6c7809723d9273e27381770eae474c378809700fa0cac02c87530eaa273c613914d24964acc90d81c301721eb444d87c1232a1b7c8cb8b5b0f160e048ef85f8a32b474c8a6924b256601f402c809709ce05dc3ab86f1139e486c0e180b90f56228c41987f30f961ea4450879102de1d4c3aa91c2a29b309c1958753232a474c44a89cf09ce05dc3ab86f1012e01f402c87510eaa45346088d5524361b7c94180870c7e442c3f28265240545368e9889500fa016405c87a911421ffc4e784e702ee1d5c37880970ea61d548a686df185a2d6c94dc3ab05a545368a6808723a6225403e805901721ea44508791139e309c8808d69015601a421e844d088637ec6ef83db086649ce2a8856102e2340a055c07d00b202e43d588a310661f2c04b802f000e000c002803108ea05ec9458cb30926067c13280aaa29b474c44a807d00b202e43d6889b0f821eac45188330fe61f2c3a88753012e273c8578c27065649cc2fc8b09229a4b0c2b4855102e24b3a613c9cf09ce05dc3ab91d30de2025c613924b2566486c0e1929aa4371d4c3a88c111ae21b7c857921aa53701f402c80b90f5e223443187ab114620cc3f987cb0f5222843c8924b09ce05dc3ab91d30de2025c0b787530eaa13843c592ad2385309e27091230ea21d4c04b91d309ce05dc3ab86f1139e42bc44a80cd018e01f402c8755253630446de86df184e442c337826504be35c294dc09723a6139c0bb87570de2138406680c70ea21d54939826304be079c132928b1ad2465c6b1528b80fa016405c87ad11361fa404b910d044e0c9493b527380fa016405c87ab114620cc3f987cb0f5222843c884e702ee1d5c8e986f1012e05bc3a987550f16465c8e1d1011b0a498493991c316b613ac23a51978ea61b7c3b88c2c939f139c0bb875723a61bc404b807d00b236246ce919703860aac04389cf0172353c3d6889b0f824a6c935928b1b3149ae19587530bf215a42a8855d24d54a2e0e1807d00b20aac05c87af111a218c945529b82ee021c4e78d4f0556070c04b807d00b21d4c3a88755019a13841318d9903ce1dc43f28c2b0d4630b28e9c4e702ee474c2719304a3a7139c0bb91d309c6378a8e9c32b0ea6138c8e99195838607048ca51d389ce4a6c2718177012e01f419580590ea61d448e98d55215e177414d8dbd1ae202e40f687ab238e228c36a86cb0f9620cc06280bf0dae442c132826904ce326c699804d014e028c249819f08f208fc0be51d389ce05dc3ab86f523a54af619585dca3a701f402c84e725360a7405c87ab114620cc3e587a911421e4427180970ea61d443aa86cb257a0e048e1818116b6004c00884eb238e11d48e952bd89ce4a6c27187510da20ae492e844f1b054a6e0bb807d06561d5c3a88d890386138c2ee92a91ada353c50c81ed238e1bd436552838dbe308a6f1c7570ea2378a92ec07d00b202e43d6889b0fd21eac45187cb0f5222843ff8791012e1d446a58d71261a01a431f8003000a1b2c0c082270dae0e9c169521b9b7a19bc61351c3812e01f402c8181000601a28cbc7530ea21d549268d9d16b22d748bdc6a516b5308e3a98751185a309c3568c22929722548e1817e91cf1d5419583c682ef025c19587530ea205dc92582af22f613148cb92bf24ea486c60884cf129603c406788eb0d62239a90dd103012e0cac3a9875524361e2a4a5c94b1bc1465e26284cb098e4aa4880517ba2f6465c0e191512536448a8cbd15122f605dc157924b012e01f4195805925ce49d495e80b90f5a226c3e0928324ba465c98152839b7e30440788d432506033a8cbc7530eaa465a981c7531b0a35c46bd877101e223ac06752e789c2138c96092d5076e1e2c96ec7530eaa0e043b88b5ca5ab138c26a8df4a58313546bd519787022d744698771019e03c46fa517b86561d4c8bd9197038607048a89195a24646546775197a2a245ec0bb82af012e01f419580590ea61d4495e80b90f5a226c3e09197255249746088dc5215e4b64941c3d91b794976157924b012e0cac3a987550f1617e48ef921b8702234c96c51df8aa201642b4855d19d235f407c816302851e2e3a987510eaa) (ReplayFast.packedGroup 6 0x252473c1c71a0633cc419c66f19d11e2e19691e687b3457c659417d812e0cac159878b04420acc04b832b09c60f64271817d04420acc04b832b11ca20cc47392d9195d239e3a882b309c61b4436a863f02fa08841e280970656016438a870925b24c2c05583b706b2443c68482a71a0123963ac87530eae02140418089191212fc4718d1690670cac97e47dd854e352a0bec2b3012e0cac0be878b9a22021427192ca82fb088415980970656138c0be83d99a320ed604292ca82fb138c9548751056608841e284e30daa18fc0be82a3047a025c51680590eb21d4c3ab8755215e0f6404280831a12345c25f84c708de234447283b51a010f663a8875304420f1427190af05661b4436b817d054601fc04b832b00b24ba40558caf01721ea4450883d07b237a4227930e87b31b5c11083c5145a11bc84243c5812e0cac06980db194a457c68c417d8442025c195817d2496342c04284e325f9088626c8bc882e7025c19587530ea21d546888d71010a05ca0bec17d0566025c195875109c61b4436b930b22ba35ec6858d4b1b0602042638085054e113c96c80ab261d05f606980db25d905de04b832b0ea61d443aa8d171aee05ce8cd819c8157071c0e58cfd221e347204bc32b0ea61d4404b80ab01b2036c0b9817725c6364c893907523c645c40bf4177a2a205ce0be80970156036406980db02e605dc3a9875104424bfc64d8c111b8a449c96942218eaa1d4c04b88e702fb025c05580d901b605cc3a9817d25e236246ce82211b3105f605580d3100202ac06980db25de05cc96f832b012e1d4c0be930704431dc4533417d812e02ac06c80d301b605cc26a81778ea61d443aa8d931b7e37d4976838116b219bc3c5417382ee13645e480ab01b20cac3aa8753012e036c0b988e71b1105de05580db01a6036404b87530eaa364c6df88e725d902ae04b832b02ee02ac26280b7044205f40bf917307b220cc8ad83c5257505f60be82218156273c11089b10fb9239e1c08a16844308841c08755012e1d4c50b48bb84d22a3a1dbd277160d088605583b7220620cc11084cf0c06208e3a98751104520ce05589cf0ea61d446fa84cf0f1742bc6f043d9a32636721dbc0ab02ee0cac1db8d7122ba11a4266925b1afd0ede26285dc82e7364c6b682b9254d02ae0bb8097117602ac1db817f22e6252c0b983c580b2017c3a987510eaa285c5338a630d5a08fc3378d2882e705dc05583b722e6252c0bf88bb139e025c03e816f065601643a9875102e60f148ad8d4b14ce298c35686a522ba46cc8b780b921fe442a1e2c32b01561d548a4417382e635ea1dbc0ab02fb0afc47340ab9176273c0bb809700fa0cac02c87530ea24644055924b220e02e43d588a30f961fcc41983b7078a05f46df8c11215e36f41ec866f254611e40098015092605ec121819f04ca09a464d80e5015105f6883919100fa1d4c3aa838111a606040be8a65002203dc07c819f048209941348267130e2c2496792dd233a1e2a584ccdf19663524028919494cb1d543a98b5d0ea22d643ab86f122f637d21e2c3b7139e464403e8059117605dc055924b220e02e43d7888d10c61eb444d87c1012e0cac3a987571b0a35c497383c50bf21e2c3b886ef1b061b6c61643c59b0a025c2a891df0bd21e2a1dbc9cf232201f402c88bb02ee02ac925910701721eac45187f30f960f1453283b71b7d29964e78177012e01f43a987550702234c0c0817d002203dc0cf824104ca09a413383b719a6329469e8de300a2030405143c5a49635ec1dbc4d9255102ae4e791911176025c03e80590ea61d44692889501721ea43d587ad1142228c44d87ff0f9620cc3f480ab076e36fc6aa8c11215e36f48d092a30c7e0f548338dba876f025c44a87530ea21d541c08b59130e0edc8bf8d68876f273c8c8807d012e0e040c080f30eaa1d4c5ae832b00b244448d083251bbe054496840ab939e464403e80591a4a225405c87af111a218c3d488a10f22025c0558dbf076e0f148338dbb006e01a421e84470872370c2a8855d0bc23712055c9cf232201f402c8d25112a02e43d6889b0f8205dc04b8757015635a45848c251ac502ae4e7919100fa0164692889501721ea445087ff117605dc04b875323762cbc0438a65232e033431f80ab14ce377e3a987510eaa1ab4354929b16b102ae45d807d00b202e43d488a10f224404055906700d2377c21e8447087249cc6fd4b2f9a4a273c0bb809706561d4c1608d8525ce4b0c3c5877111d62cba8ddc7530eae1d446bd86f11bea465c31f91bd1845465e04380b90f5222843ff87510eaa0f5c3f2832503ce49dc13082650599299604388bb0ea21d54532519581ca028a8a6c26104ca442a532c26314ca097a692c9cf232205dc03e8059229a4a2405c87a911421e448ca8d251aaa07b48e390671b7648046e44d2580fa016405c87ab11461fcc3e584e31176025c3a9875507022d74469818102fa00440cf824104ca09a41338d2500b202e43d6889b0fd21ea445087ff0ea244448e383ad241546564e7919100fa01640bb914d251202e43d6889b0fd21ea445087ff09c622ec04b87511aba36fc0f69111238e0c943659277256945362718177065645342ee8d70a29b45344e7919109c622ec0bb829d257a49746c184510c1635f28c8c1c325fe448a692cc8d2376))) (q (ReplayFast.packedGroup 6 0x333c6bb803302b601fc3c580b9098a37b4881918e8f1701643d487ad1142226c3c887c100ce050c0a0843d0aa20c943c545dd82fa02ac92587b10ea61d54042832b033a03f40798029004e05cc1ec910f24fe016404085dd129602e22eeca2d2496124402c805f0f521eb4450889b0f221f042ee866f198247a4019815b064a019c0a1843d0aa21e2e11980cd086517763d488a10f22016466f8033140d02ae0be8173012e0cac3ac87530eae1d5444a85dd010a443c0ce80fd0f16071c0558ceb1a0633cc27085f90c06457c2ae86f119ee12fc6428cfb0dbe125c91c896e8f1705cc0be88950bba1d4c3aa80850656067407e83d9221e22bc0be889502e6177488787150e120d64411878b1297133426791528f17481404087530eaa0214195819d01fa03cc1ec910f00b202e43d487ad1142226c3c887c113621e2c4a591f919ce32fc503c15b00c9252e040805901721eb444d87e90f5222843ff879d04ca28b4167910d0d4649dc3f2822b08de00140f4832d012a339413d8c848f1701646758cc50f16353a411c7530eaa0214195819d01fa03cc8878a171045177604b832b1a421ec46868d171a12020426785dd1067071c055919d19c1177606c8087012e28b402c87510eaa02e43d487ad0f5e228444d888d0f221ffc3f488630bba338419683d7044e1a8c0f3914c8bbb0364043809706561d443aa919d1a3a1dc42ee802701f6098465c8265239a0b3c0b486df2532346a2eec0970656467468e81530aa2179a248c8331a0512366c78d6d0cde36720bec4e32552138c0b9809706561d4c3aa85dd010a443c8a3819d033e03f44a582b902fa02c40e381cb015633ac65b8ce90bf21574019915f0c0633ec64292db247209a4226924482fb05cc27185dd010a443c19583d90ea61d540ce80fd12960ae40798a1900b212442fc8551091a352c6738cbf1ab201fc0ad81430f7a1f0c450888d0f221ebc0be80b8891b138c3a9832b02e617740428755033a00a43ab8751091a1b2c21a89cf8a1a1bd24cec9e313c20eac4fa448d89c61d4c19584910bf215440b985dd010a443c1ec8755033a03f44a582b901e6286402c863f091a468403f81ed0fda471c43387990f8a05f4679832d029105f6263860302f912460b984e30bba0214887832b07b21d4c3aa819d01fa252c15c8a1900b212446a591f919ce32fc6b1807f02b647c48b5449182e6138c2ee8085221e0cac1ec87530eaa067407e894b057200a450c848d139e267424849cf8ea21b2c38487570e2610d421d856d08b61bd24cec1ed00fe016431f91c7234213343f68cfd19b2219c196815b2315252e19587570ea21b4406780ef0de91236660848d19d1177650c809706561d4c6868d171a1203642ee85f90ad215746708d1b038e37fa2eec0970656177468581ed0102343406c80590ea202ac68e8a070172471c4ce48af9ab212466798ccf091b0cb40ad913887b30cac8af92e282ef1d4c3aa80850656067407e910f198233a40bb8d4a878b180c68c43b5a512441c6b6417d878a357467b8cd302ef056c8e64173945a1d4c3a8817d02ee30440b9866f24f505ce0bb8173055a35c20bbc17d06561d643a987570ea205dc1ec924b055e0ed44a587b109ce022424684911b9a4bd21ecc7530ea242bc0be889502ee28b419580590ea61c543848755139e0214887819d076a0d6407980fd055a0f642fc8551104629943378d5919e6333c0f6832d02b605143e1888d0fd622bc1164a65a21e35dc67481c7142d208e02c8d031b0a35a40e3832d13621f0c44687eb22210f6615687530eaa0214195819d01fa03cc8878097145a016405583d9142e45744118d5919e6333c0f68771065a056c57e8141047e1f0c544888d05aa1fac59886a30459285e3a98755010a0cac0ce80fd01e6443c51680590102133c3378d4b198233a40ad832d02821f0c44687af0172034c8af8c9087b3025c05587530eaa0214195819d01fa03cc88780591b0a38044d8807f22061f0c44687af07b202e24e7c097145a0cac02c8d211a12345c3d88081099e021c924846d055a4c2c96c8d07191202ac68e81e901a61dc43f286a314fd0f6606983d88f63025c9524177945a1d4c3a887b102ee492c96a92c10cde42bc26a8de09297025c516832b1a3234846a191f682ef025c3d8894b01560334063817d06561d4c3a88755112a273c887819d004e03cc07e8263215e05dc26a83c4939f135468c494b819a031c04b8a2d06561d4c3a8875509ae43bc26e8d191bc20674337802704c635ea3d8c0cd018e05f404b832b0ea61d443aa84e10156273c925927f1296443c0ce802701fa08d4857863f249649fc04b80ab01b6131451680590856285c03f80b90f521ec445088670f22223c532866f104637a43b886d90d71299606d80591a06337c702803302b6113c0334a178eae139c3768d851afe360c3b886d9089e2f5a4e7c09709c202ac0be889501b60334063832b0ea61d443aa894b221e067401380f301fa098c8578177898a28b402c817700fe02e43d6889b0f8226c43378d5919e61e2c66749b180b2340c66f878b1ad105de26280cd018e016402f81771a9633a4040832d017245f48f4494b81b6131406680c7012e28b402c87530ea21d5469090af23ee345c924846d04be02046838c8904ca02e401a84972356) (q (ReplayFast.packedGroup 6 0x1f043f64473811a1c5438487a506b222bc23683b703a6168406480cb0ea21b5431f822100fa06fc3ee8cab08e642a46b18def00b60a9c06b83d6915f02340e987150e121e941ac8221011a032c04b87590eae1c4c45783b720d64adc2398043070220cc25c845907b6118c2b68432915f1d643ab87dd097e22bc1c08491106522be3a98d7b1a96324495b8497065a2c4a419c7530ea21d5457b8af508de2bc23d2c1cf011b023404b88af18a902360468097115e31a2046c07d10661d540468751010e0ab412f826508da49240e186dd115e1e92463c7570dda1d6425f87dd1196231c239832d1846357436c8d66918f231c59586ad0d462cc2465cd69065a1d4c6fa92df258a125c58947a5812e1e9463746dd81e21b72457c08d010e1d543a882ad115e098a3d2c09718fe133c62d805d0f49231e3a98751163e2ca42378b14918b03c4461c4d7019d22be07487c2906702342718751055a4c2c36847dd8eae1d6425f87530eaa4b1c67b8c85092e2d245f283b316251f0e00e806e8f4b025c62d8c7318b2312c153803b092e035c1dad2590129023604683b5106634421dac1c30382448c0bfd19d19dd02368bb809702fe0ed495287dd011a31a407487a503c9023638a870906b205cc3a987510eaa0e040468d5919e637ac02e81ed01f20cb457e8af70ee21ab46f2822d09c217e43f685510f83219c3e28148811b1c54384835902e60e0445780e9011a231c196876d1a0512461db84738b424b1c1968d62811b0e043a987510eaa230c4628af515ee11c42d084910cde11cc07c8d691c0213840f685f90aa205c40a487c30f82223444d87870fee1f3400b824102f200bc0468265033e028c65948c98cde499a463c76d1ad122be04b87510eaa316c62992f718fd1f761da92a50e2a1c240bf835902e61d4c6b88d771a9633a46c2832d099e1ef427085f90aa205c4301809718ba03a43ac87571af6035c64880430fba12e4411c45900e51f76021808301d2489c05247bd8ea635fc95b87ad8ee22c921dac7150e1205fc1ac80970eb21d5c15982210f5a28b46888d1718aa34246708d1901d20cb427180cf01060ed447247ad84420acc38a870902fe0d643ac87530eae1d443d684e30daa1ef496c85f90106157421684bf0fba36f497f8dc91936370c24b844b11c11f763aa8381118a23641d688ce8f7b088415987150e120d643ac87530eae1ec407480cf010612fc3de8dbd257236fc4718c9a8f7b1d4c3a887550702231446988d511a24b1c237832d1ab11ec638a870906b2025c3a9875518b6314c634906b184d1eb611082b30e2a1c241ac80970eb21d4c3ab875118ba35c46bb8d4b19d203a419684e3019e020c46588c9076b12fc23788c682ff05fc1da92a50d5e0f661ec90908f4b469c03746af812e1d4c3a8875518d231bc63f83810cde2d648ce906a876b05fc04b8751056603b427186d5019e467400c83b50d5e31521dac0ed076a10b403846af812e1d4c3aa906b143631a22eed1e102a10f668d39082876b47840a9432b8b42025c3a9875525e631a20bfc17322ee025c62e8d771a9601741958d85099e0f1405c817f012e3174074875900ee11741da43c58f5e223443183c5233a35fa1e2cd771b0a133c68587a51ae105fe301817f1af50ed622f860c80f3012403c432b812e317407487510566138c36a80cf00320084038842d02a505fe06b8c9102ef010c8a1417382e60a8c1508d5482e71f746b840ab848200440f681811ab216846b14097812e45cc05540978ea21d4c85780ab06561d4c3a88755076a02140ce802723321d4c3aa83b5010a0cac0ce801b004e05cc0558a2d078a05fc246915f223e27b4645821705fe025c33782691941025e3a98755010a0cac0ce80f3228e067c05591ef221e025c0568cc102ee33a4019815b249d0f168f180aa876b02ac195875521d602ac195875525c21ec204bc9870156025c195875505760f1a04bc0ab076a025c91e83d8812f0364055809724510ed605583b5052e44ca1dac0ab06561d4c3a88755076a02140ce802723320f140b980ab145a016402f87550bba05fc24684cf0d5e1a9c358915d143e08fc8d645dd878a13141da8085065602ac0b982bf019e03bc98243c581560f1415b85dd00fe02046bb45dd945a05cc05583b5078a0adc15f848d02fe016405c87a911421e440bb866f222a35621e2d13301550ed60b980971a1a345c68483b5099a131c1e28d1c876b025c68b808101560cac02c8755017242043d687b11a16226c15f87e923920f2a0b9d15101571d4c3a880ab24f6025c05592151a221d4c3aa80850656067407e8ccb02b603cc013817307b228b404085dd1aaa492c6b883b50cde304415e87bd0f1607249808dc48f1701643c580b88f7b1314954478b80b21eb444d87c1252e05022eec081012e02ac90a8d110ea61d54042832b033a03f4665815b228e067c0b983d923f647343c988a30f3e17740e48dc525fe457c64d8497012517760b980ab1b12025c90a8d110ea61d54042832b033a03f4665815b07b247343c888a10f7a1ea414d808101e6016405c8143098a13342a885f91b8902ae3a98751215e02aa0bec6df09dd02ae516817d0156492c3d8910f11ce05f4055924b0f621d4c3aa80850656067407e80f30052009c0b983d9221e49fc02c85dd19e6) (ReplayFast.packedGroup 6 0xedc895832506b235240e7909103d2067c11387ed10ce1f44432817b0bc203cc94346af9a72363c3ad87570eaa35dc146838124dd11ae04380970ea21d5463080e7225611ac274c01d008648cc130446b812e01bc63043c5811a05cc23084e9099e1c5438483c508d60d640bb87ac88d7133c1e280e1010605cc04682c10ea61d443aa80cf08d61abc1c0866f100202ae0558b5888d7025c62e84d510010f1602e808d08c205cc50c81c300fa11ac3de8c9101aa0f1405c44e9812e1d6c3a987570eaa31fc6c292611c0244ac2d0828d1a92099c5474461812e31846b68461100112363a88755091a49349334473810e1d6c3ab87510eaa449412f446d8bca02e49118862877335b43b68d9c82e711b43ab808d0ea205cc04382b90eaa098c0f3802b003a286438a87090e26032c0e781d30daa1b441ac863f07721bd4849856d20bd0ee60e981cf012e316c8358c7918a6017493b822901f20cb41dc446d8eae1d6c046875102e6021c15c875504be098c0f8829501c20b1e27180ce82e7070c38a87090ea205cc06480cb0daa18fc1638d591aee073c0e9835919e61f046f242c78ea205cc06580c90da21b5405e808d0e2a1c243ab81cf03a60d64235846d058e1ec2236c1d3039e18fc50c8d4b1afe33a402e85a101f20cb493b83b9045511ae046846b0f7a1ec4230847288d71d6c3ab82910e2a1c241ac80970ea631746b68d4b1afe33a42d0832d08da2a12163c04323621bd20b9c08d1432070c03e809702e631bc6ac8d7700ba07b41c08177058d0cae1e68aec858f35dc6c7809718de1d6c3ac87530eae1d541488ca104d20354547824115261fcc45187ab0172176c6f286031bc212fc54684e909362a2c22c8dd082e702340b986030f5e11843de8177065502ae0218461070203bc3018a19038601f43ad87570eaa16846b1805d0156228c3d587e708d602e43ee82c7222244ac1d6828d15251f761c080ef0ea21d5459e846f115e2cda235c0432126180c6fb87590e021d443aa871308e211ac5a5845d096246146ec854d19b214c45a840ab80fa1f2c3f987dd01550cae3018097065631e23dec381011a28640e1807d0eb61d4c3ab87510eaa0a4445d87bd04d2035454788b9152216842388d63017207b493248bb812e1d4c3aa906b1176312a230c38101de1d4c30180970eb61d5c3aa871318c236642d088d322560a346968a8f04d6325402180a7220a01c4230909321ca33146c68d970a622d3a3d7c6031432070c04b8c5d1ada352c6bf805d099a16840bb809718ba180c6bf807d1922035405c87af111a218c30585e11afa15442a98ce902a600a482f48af8a0201ca3c0c7af017105ce04681730f02352c1c081771a9e352c6ae875b0eb21d5c3aa8291097e323424b826915191e060468173100205dc3c04895898e47523c0c4e50ea617e42a885d514321d6c3ac87570ea21d5414884bf0f020e0444a8d93194a09a45488a8f08de2a3244ac4c7112a325406e81712382321244ac4c70702039c02e81c300fa1d5406b849701722a343d4826904d62284696883d008e13b421e80708f0328646b68c911af603542638780900305dc23947dd84ca46a4882819f19b2124607b817888e71d6c3ac87530eae1d5414884bf08e60e043de84911b2637bc13485a1151d1ef63ad875705221d4c3aa8c95195616842368a8e89231d4c3aa8497151a2d2413485a11b3111ce3ad875705221d4c6b68c911afe35ec2d08497153a11b68958c8a82e728640e1807d012e316c6398c5d18c2017406e84c7070207b405c87ab11461f2c3f9824104ca09a41338c4b18b2020c026910501c2313c05180f7033e05e2046c0970e2a1c243a887550e26023406180c9037e05cc6888d1718aa3424040805d054e11cc9528d21249211b412f8263099e341c6448265003a00ec24883b501ae346494e85d50ee2073c849835919c2346c2b6832d0aa62c72248c09718aa126424b8d1508c23462239cd09054e017468b8081037e032c06480c30ea21d5411086d51a3218fc263847308da098c64481e7092111ce68b82211a32131c06480cb0ea21b5431f8d09012e31540df847301ae1ef46444473854e01746804173811a06fc06480c3012e1c4438487510eaa01f42398c691aaa01748d18173112a304490487dd1ae22004131802b0c9e37248318641092236fa3eec47302e630440468d551b7a1c54384866f039e0d640e98cef012e31a405e875b0e021d4c38a875125722c841948da100de48841ba8047064105ce2398dbd012e31a404680bd0192030c3ac87010e221d5c3a88755044236fc6e48173047a49242368263100234cc31b84bf003a125c0398a4d08b218a46dd47a5808e42c20b9c17308e6023406480cb0ea21b5431f82211b7e35546de809718d21e9464d87bd808642c23d2c4c72346017403e81bf0923035c3f244738e2a1c242398d590f4a1f72239c08d03a61c5438487a506b211cc04680c901861c443a88755092208f4236826300561ef43d6864f20c51eb604b875318b6314c63f906b18f20cb43d647bd8e221c2432788c689231ef41c08491115d1ef66c28d4b19d20cb43de48af8ea61d443aa8af715ea19bc9624473811a1c5438484731ab2073c3eec35919e60cb49508a028f830cb407c82a700ba1d4c3aa838103da2bd457e822d0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x21c85f489d810e42d2244c0890911029e04180a68c6f1c8431b431f8e4a0c7a190c7250641122e044848a891f022424746838ea21a0a131c08704c5096e043825a84bb021c12e425f810e097a44ac08711390986043826087231d541c845498e4615222dcc7530b711a1e3a886868b771d4c2dd45bd8ea616f22dbc7530b6d029604180a48147020c05140a9810602a231ac7210c6918f6390863c8c731c8431c463b8e4218ea2a7c7230a9d152e391854a8a8f1c8c2a3454d8e461532342c7510d091a263a886888d031d44340431d8e4a0c72191c72506450c6e392831a8e9b1c7c3a643978eaa0e5a1c9c75507250e3e3aa838e907302148264197810a065a0cac0850329066e042819a8b7f1d4c2df483388d20c9a0b9c08702e5207e04b91d690031ccc86647f38e4a427a3f6c3e32135118e02484628fd3025c63b47dd812e31ca3e8c09718dd1f2e04b8c6c8f93025c63247c1812e31823dec09718b91ece04b8c5a8f63025c62c47af812e314a3d6c09718951eae04b8c548f3f025c634476d812e31f22f2c1b30bc91d2614387688e130afc8f947018c4200b2357c68f0ed1179607081e48bbb1a643b445d78d3a0a32274c5930e6a1d22248c1cf0bb9123634e84b888db070c02e832d24810f661ec91dd0292176c3e283c507750f662ec85d7114a0eea1e2c867103d0ede06c816122710cae15381c3070244441dd87e91136206a193d15100e106764108838817322843e4408da4da2e5a038c08d00e2021404b87530eaa07340ce801b210631bc6348081039a451c0d3819f22be443c04b8c6118a647946258c4f053a016c0e38039064e02443cf88a30f56225405c8c73099a180c63c4327812e0994134920518b902360468071010a1d4c3aa81cd033a009c87a9224844300a4211408d80e202143a98755039a0674013808d02e71d443aa9230811b1d4c3aa8071010a07340ce801b01da443c38a870906b2025c046806f18d102363a98755010a07340ce801b22be28b488780ed00de0edc04b87590eae316c6378c5318ba0cb4237866f011a31fc11084be811b1794580407180e2492c0468173254902360468071064e362404b8c6901ce492c6b88dbd0eb61d643ab912b00de34cc14680450086469c02482671996326c2748dba864f025c63480e708d902363b68381011a01c492587150e121d541e2870107b20d4c248848d064e1abc1958cf2864f1d546db8d03079a0c9c5764491857a1c54384875506a60edc8fa92c70922363c195cda724fa0caa248c75509222802380c0e70eb61c0438a8709225601dc037804506420df42cd87488f53073c3c4c33d02a10f160468071249605cc04b8c6118de1d5c63f87af0c061bc41e2476d811a01c4925809718ba039c6bb8d6d0eb61d643ab912b00de0a340228043234e01246608c91191635d4274c4c1034212644d2408d80e2492c3ad875701da13a43c4876d2256023407692348edb025c637876d18fd1e2607680712496025c62e911d00e2025c9258c5d225603b4157875b0eae4aba274c17300e111b688e846c8923168496383271b6111b607682af24961d6c3ab912b255d11ae0e780ce877300ac211424183de086a0bfc789048d05ce27192a8811b4474149407180e202346888d0d012e31543ad87570eaa44ac2368d071a160a34133899c80e3023403e80711b7a35546c48241182248240b981d325fe037436f817f012e31a48958d3305360174885826708da35c2120cd551b12025c634817303a64bfc120912b1a650906272807d048205fe0e0817e848307a406e84c7053601743a888950fca1ea431f88a10d961b543ff86d7057246fc16741739b8a168404b8c69225611b46c48d330eb61d4c3ab8d71051a099c4f440ab808e01ca038c07d011a025c0e18a1902e602ac0e9860300e231bc6ac8d8f1bd6378402e84cb01ba1b7c05c87a9114220f407381e5234e1242038c08d02e602ac0e9860304820ee423584cf0eae1bc450c81c300fa025c3aa84e90f5a316c8e28d5d01ce1b7c0f291a700e210f4279884510421ecc44a88d7075623ba3d6c07d0386023450c81730156180c3ab86f103a6090426783b908d613a48e78603012e1c54384875518e61b7c3d6835918a60cb457c83ab16611eb60e9919c89d311b427445e590660eac58b43b9811a05cc05585e507711abe3a88755070223222f2c6030eae1bc40e98241239e0f12120ca19038601f46ce8d691bea017426380dd01721eac45187cb0fe6090404b846d18fd12468b080708483025c63f80e7038601f46c2926103da09041328269196646a4882819f0922337a274c09718b645d4639805d08c302e436f87a911421ffc16943c5812e1d443aa8c5d18e60e043378b62815705cc0468097015631bc6f58de50ee211b404b8c6f22561aba055c173011a025c3d6846101560f1463c846d81ce021c3a88755225613a403743c5899e28640e187150e1216843b883b706b2073c1ec807d012e0f1407081e5033e06cc62785e501ee21a40bd88210fa50f163a988e923ca11b2055c08d02e611843d687530ea21d543d783c51afe20041c0866f01561ef21e2c08d02e61eb438a87090b424b741db8d4b078a073c1ac47af812e317483592dd18f1118623584608f5b28640e1807d012e1c543848c7f1ad2380402e91030b42) (ReplayFast.packedGroup 6 0x36f602a802c9b7718746dbc73b0e3936c606080bf0da1369e04d82909b430a640f58267048536760ea810302b1366627084389ad3136c6b44d9785da0e8418e4d93871a22926c7c73706e61d326c6c3c707162c1a6c4c0e3014d0b8e3b186010b710b6e17180bf05b536162e485469b071cdc3a54d7f8a4a16e209bc0fd032904c609b801b026135f628f90e49af70adc1e44d778bda122a6bac51f0a8d35c615c889c9adb1a2c3b44d6987c610d26b3c8092421358e18386f90c5d109634986f48837106c00f84249ac303940534d5d87ba10726acd0cd0e1618da6aac80f0601353e38590cc9a97170c28f85489a93121c6424d3d85de429a69cc211064134ce0c681bc9a5b0af436a4d298e7a0d4a692c51d0a953486076860d03a6423a68ec8490a65346e28e85489a330bb418f4d1789ce15bc30648179092205a68ac6150d0134462e38d0d831a16e2685c61900593426093854c9a0f186430b802c9a07147c2db4d0185aa4c2267ec39b0ed133ee0f181e1019d33de094832099e71c0c3404cef902a1f52675c6150c6d33a6129838e870b0ba41c24ce783e2097226bc4d70a22033a476c6110ce9236e46d877711d9339609485488b5314642d44ce1856e0e349034cdf8102133c4354cd981064b5a669c01b042d333e3b287670971332e1ed84570865331602780a499832d5497c83dd20f932fe18b8051043932e665f81c1197132fe65f8f2703923dba65fc1c70386072c7954cb9838a070c7a64cb781b6034c06c8ec28b6307340f185b09943328472782ab1ca9230e0e980ef118532ce8b6879c995f1c94390821c995700dc06c844900d1329630d868099430a7c14e8e6a9937010c0524c9582064872648c5f50a4a16da646c1d502060652645c69d098116c62d888389913071c1968140990b14942e085eb0b6d31fe07e81cd034e065263ec2190742086410d82f106392a2e1ed8569151531e606b803d0936025263bc44b0e8619a2546c68d151931ce0ca8199021616da46bc26703d6235a637c0ed233d228615081ed07020cb4450446588ca01da636c553029131a601a80688e03188c3804c5d85663172632c02901fe040421d8c618c86192438e4c5d8dd20b8262dc6250e3931662e8876898ab0f9c1f2871c906f01fc151883698a704bc627c3a1063505fe03f82a3070205fa625d135045111b6196846d227a089a613c28520d9309642a85e69847135421a4c11a432091a450c8a1048d2f2615882d8972f0ac48674b6385da0c6a5aec45f00e52d66270843a96a3132c76a4b4f83b6033a5a5c0310886126c5a4c067167b490c0494b378f362cc642284f283bb07740a84b2f8d1e1a1a595c01921052ca630a8634960f0f1c1e4839d160d23be15081ed00fe01748d292170f0a1fe44774b2585660b62590c0c903c92c7e307862e962f0a948d24b158dd641b2589c4cb10d52c260e881e4960f0bd485348c58562077c4624a8f83be2a3a57ec12f026e03fc18d4af98da61b4430d868695ef162c28e90e495eb1afc067470983b61c22578c153005210ca54ec3df0841261e272898695270d2c1a1871c95230a6c32086db0d692a3e15f908c951b18543434a8b89c210ca544c0b902f52a1624d809294cb0c941e04a2d88421a648444a1b89aa10ca50cc3db0839285e015841e940f07cc10d4a018e3e1da24d8c29b0c821b6c8558228934b009c10f499d8a62046a4c3c2bf0da525be0a1926902f5252e1ed843a91df089c123832511a123a62a8863f0875239e2e7876891cb44d410348e3a3b601a2470c4e320c9229e06c844d114d228645087f4851f0afc163428b851e1d9414548d98a061bd246bc2992312090a46ac45d015506e60dc80a291a70afc1e448d186fe0f02467c3db083d232e1ed842091931a4414848c78efa0b323a4c79500d10f860dc81bb0ed10f7e1f083df0e390a2614487489177071443548a78dbe132c27748a386ae054a450c785040d0d5e39e8350869f0d3c387835686e31d0c1b843d983960f6244fc4d124f10ed603d83b48fcb01743f243d780ba0f5a195c05d0655226e03f923e9133036c6b045e989a217a20b8c2a702e1225e03d924491271c7c84a48918eaa42da1e8c07b07a1223e15091b6911b025c83548898ea642623a7c71f0e9d01a602c806880cb0164032406b80b201aa033c05900cd01b602c806c82f301f40bc422780ba089a04ac07b0129090e03f824282f701f40bd418180fa0602048c07b012111de0408476845b0174116422980ba08a2115c05d0455052602d81488287016c0a1414580b605120a3c05b028d050602d814088eb020423a4479810211e2049c07b0125091e03f824688f7020423d424580fe0912274c71f09d1220e44f889690a7227c4294871913e21c243cc89b10f11f8644d87e08f73226c3dc486b91424632418c8a1111120964508830901f209440747fd904a1ff23edc8250fb52136435884c907721ac41d47d990d61f6243fc893110520be449882e90e7224c439487d914e21fa410c821112121ee410887c90d3208443448579042215a422c821108920b6410882c90cf219c447486390ce21ea3f1c8670fc521564468862904f223442a4813911a204a3efc8a3104d1e1e45187de8dfb226437e40178f0e005a103c05d040d22e607c805b22ad22be04390bc914b)) (q (ReplayFast.packedGroup 6 0x48fe0ec923ea3e3174c8f8516f8d2245ba8e4c1cf02a5425608191c89bc70af46f148d383be234a76ac0e5212933ae2e38ed491131a4c67543d181a60f4204bc09711114b063a98755033600a43a8819901964be40eb8070a54b0bbc9524d158d1a34521c3c2b7070d225615a8894a57b4af412e52bf87ba1532686cb55091600ac1f48d0d04c14af615c82ad0de54aee26d848aa57306342dd52b78b721c6c85352b58ec64aa2959c4e525630ae406752af81c2029a956c4e10aba332a954c5950c1949ee0c6927aa54f162c2a352a587320e3a08ec53102394a8e013801b043906e607081b8a5430cd411b529d8c2a1a3431b4dfb9bf61a0a94dc2ef07320e4294cc0e50151466e0f6919aa52f0fd476950f5a1ea3db2497c117125e15f449a52918b92152270bc16b1c2d198e32f8662a51f1cf439d843697a32f345e886a317a92f3635486a517994a2e51d86638cc629ba51ac3f507e628d2935c03124d543c62b190f0a51344f40a3528783d20a9c1134c9b81be326a941c04520fd49fe0f8821aa4fb170493dc51f0b7149e606b84cb076949de38e83df24eb187c016527387b6286a937c3d5092a11d2936c67d212522be0fb88aea4d7034c6ec8064a4d3073c2f252678082110431483f8a4cb0b6434b82e0a4c306b42e08196a4bb03b40f282d905c248162e683a32409467e00f83dd233e0bb48e246cd83de08ea365c6cb019a1b32838c29d01ba1b94838525b809e028a92cce2102c23b9a927c84109d9493603b90a30182492e00f84328fc31e843f08208a49306a405252458a3214ca920c1e923a548fe2d98196913b18143b44387870e227291ec32519c148e66a5841ca46707240a052318ba2346a916d0cd0e1a1522914c26d0129489e3499170a4471784910c8690f8d1e3e3c784f0a43707a41135215873a065a905c84f101e0c22904c0d9053621ac6df879100060192899d2fb226601c2903c1ed0fc946be15091aea40b1a5c3b45203a5ca1ef23e8c8330fa1480673c84991c25415e390869920ad47ee3098636a3f31c9482b51f7854e2d7a8fac4870d0147c634e80a1098547be34a868b091547b63498634a3d31f7c3c951e78c1e18aa8f2c69b0ed108969498791044a21aa8f1d291059d3d1e39b874c9e1308b489e81489cbf397c7a3815b1e1147861cc8768a0af0e8482b51df8b8e1da28ebd10f242144063b09100a3ab007411951d385361f928e7c7170e3608028e6c39b072147260ea856102a5471e0f482a904514716099812d0ba2151a8e1c4ed2383238c420488f8086223a8dfc4e3086923d647f88fb06d623d28dec0c1017e1b528ddc4a9236f0f7424451b3a1c608ca8d8c0a3014e46b61ce9056a35716840c051a983960aac9584de5853237928d3c1c101f205228d1c05b0392485a8d0c0e10352028a8cfc52707d61c728cec5b320dd466e150822ca333041c2b28158826f06bc09b5197838e0522648c5c508fe3242447c0df00e50b2e040866f03da1f94114888f0fde0b2c41086b4a32b0da44fe519389be19e41f5848aa323054c1ac518f82a600840674fa3846a008c067408f811e3e8a8c6c51d23171cf438e51898e6e43328bfc59921c90c161f9853b1096213c439880f0c5e1be4182517d87e645ee308862aa2ef14946b485b6a2eb0fc4330862aa2e707446e64d718c2a2a346b88680a2e3184c31a4d5d8c6e18d402a8d5ca2df18541268682a2c30bcc0918320a2bf00b48258549024207928aec3a30d3a02841484fa3834a435429c4221803608826aacfa11f5619bc7da462d8c2218b46aa88769897312c0344a2d8112020c0128019145a12ea759c1131f453abe8ae8eb3092a3aba8aec49709323d4a8adc7330e9534761f68d1ca2af164485b46fd8dfa454e4268532a29b1a4c3b451498ba612fa8a3c5950a8d202e439880aa2870b9c18151278b92162468d5125899e448e35c8867242d44762c691078e6a43327e2c089010a170c88343318e620cc27d1c5170aea14d279ec23f08de3f1479e832d1f45445629a91118606443e407884ea20f147c2de510380620192880ccaf052543fe439862aa1eb3c340d08ed0a1df022404285250b7942fe018806724860f4285ec77311bd42de39a874ca16b0ad40fb8234a16311243148a3aa1570abc87b50a9809e029a84fca55148e0fc451b41fd83fa07fc38e509b8e3a07fc853509980fe0a6490b50959ac20e8c052509389164be42e28d7ea1230a9c0e591a4a11b075c1c68194a10303b48b3507581da41ae0e980cea0cb138c21c504d855a09c47b7c1f104b53d367938baf9e9a1dd43bb8bae9e9b311c3be8bb29e57303c3bb8b889e4f1de45d8c7730ef62ec276cc5270ace0f9c38e4ed58a4a3432672c5cd0b1214746724ed38c2218ba761c055153939566e680cf010a429a727c497092a3a6a702cdf706f5380642488809bff3a840b18e8a9bf71a2434784889bef1cd42c890cc9beb03bc0708e9e96a32d4476c84cf1da537be19283c305de0dd26f6c66f11ad37ae2d084749bcb09a46f24b51898e2d426f4c05102653796048922d2475378e325823a9bc3070407c81789bbf4a342774dd9a48602424cec03f1339374633786b69b9b021c15b80ce9b9342bc8378dc58d1e1a0a3dbc4470a621edc0334dc381ea03e474647b78f6e046a6dfc05b251d) (q (ReplayFast.packedGroup 6 0x134c99241b981124be4660801f01c206e48d891a101461c1c8538bcd07214ca602a8420a64f00ac12e53258a0e2d52991c0c1019a0b62990c0e101454c7e0898936a60b172c982531d847a23b25bdc77716f54446888853aa63704543a0c74110e9026e04d86951b4d4b663b192d8a62b141c98a81e486cf0d9c4964d0b8c7a18dc20b8d0aa6330b9c1805317a4a21bd2931d2630de9026e6d3809b0a0e4c543768b250de94c5607686f4a6270bd4988c73b06a94c260768b2105b12d9e3aa839d031a2d9a442c09911094c16283860ca5e70b9c1ae820506014ba62cd90cca5c70d6c3a552dd935e1ddc4d452d98a1a4ba295fc80d0fb2068a95dc16f0b714ade07882d8a3fb14343764b678b721c143b44885826606f224ec04d0149026e1cd875501362d9c24e8d17140216b41c990a70e320bec17a91fd110a0f228fec0bd0196122c00f83dd014a0a4c31a821c97a7202c183483b90761dec5e94d17910e2e8e54087771461221e3bd87731465220643a8877101e21344408306910b02fc06682d509160a4400f80a491031bec29c4741909a14ea24ec49d0e8216a224ec49d0e831c7c8fe449d893a1c848fe449d8ce608f404d8b6708d217048fe87050b7205bc987874110e2127441dc9df0eee271224ec117110e2e8447683f511022214424883b0a76345c24e4887822e1ddc61b88ed110e1f6c0d1487196fa1ddc5f847418ee61dec9878b7f138e2e8c1fa81170c2223b44408871109218ac3a0853aa3fb17044ee51d18a56064c2dc4e0189a6122a6d3c3e325752d9e2e3818d25c5026e1cd809b011211fc2e292b703222d9a684c2f5077e0e3a5b3c39b0a0e2774383838f1a022d9c67ec2bf0de12d9e6808da7019d2cfe972826293bb1d5467e465b8cb629a24e1c0892096151c2a483dd024200b240cc089005a04b495f476b81960f221c2c5cf082a342204dc09b070a174c1d180a10ed64b7498290f3261206f23b5c3a30ba61d5412587690e3e3d3440c885c8b47168c3bb87731735168e5ce877b185d0e163b58b870ed6168c11e84691592270c3be8775173a271c1c28b42938727743bb8b3f17320e144e149dd93ba30b41c28b668ed74bcc2d1c5a30ed5303660687750ee6302a606cc0d0ef2303a3b5c39b0eaa172c50085a98b521ddc96c45a997161dec60745a387361d542d185a91e99168e1cd8755047a11a498885cb0a0e28043b4860d0e4215bc33985a30eee1dec6178c370ed6277a2d1ce010ee627145cd81170b4538064e38b9d17461dae08b85191c0223b2339d1d10eee47f22d1c5190a6a212c423887f10b219cc3b585a2a6231d542e58a01261f4c2c3bd92c6a6172bac3bb8acaa61337a40998295003a4c1e1568262a60b009c0148263019a4be296ec0c901964b72981c1d7078d4c060758072a5ff00a400f8132a5ef007c10e45058a0a033a40cc7550746174c04484df25f20f748f8850b019e1da40c2870703a247322d4c5cb14010e160ba85a910320e12979d2ef0dde1bb415684d325b94bc64268874a5df137c15c92dca5cf0fac1ee8634a5cb07fc0f88636a5bb098c01592f89c03380429a52d781e20b825e7c6a50d5a2f3a868c117022a240283dc02d05fa416e294871c983f14642d48533a1a214ca5e9c773138d061e0e6819681371d4c2e2809b0746061c3b4871f1e992f3615b8cfa830f061c2e28bcc830f022423f8bd301420e8c0c38c1f04c60ab496b4c438eee1dec5b44c1f83e2340414a4bd38b8a06345e6d05b0b712e1e5e68b8b0eea2e1a5e6c7770efa30325cfcb810eee2fea5c2cc090eee2e1233ac7771585026e04d92e525aa17142dc852b0e2e1c3438285151afe11fc2418753011211a45e68bd318864b3433a92d3005a07c431d840b086519d611e82650ed22e7c3be877716ce307c61a82e90c9e184461e86750e5a4b725cfd07b0eea2cfc5c88b9f05d21cac3088883110219d283dcba320f62e5430882e90cea193c4408ba70e5a220a621c5c509061d4c0448c4325a600b40f8876904e64bba621c7530b8a11fc241876904e609fc973850308652f4e56485c50ea61da413992ea979b026c2e285b90b8a1d4c382876904e64bac5d4cba90eee310a5d6cbcd17a52ea65d68ba8a5df1bd424f863aa5db1404974c59b0c194b9e26186f111b20ae4210801d04c54b962e292e38b721c143a98cfca5a7105c109863a8137026c9698ae89acf0d6c6b352df90120c0a04dc47f0906022412781930736171404d52dd91062202574c1cd03c92b2656487750efa2b32564cae90eee2b22968c1cd019d026e968802d0a12026c26180ed00aa0a5296dc36106da241a905d20b0a754b663b98b88a5af0ae437752d583ee0ad413152d3817e02f4131802703294b461258191019d4b3e3b98936a59b0ae436852c78ee62b328e1c0db238546c63aa91b0906f070c41b417f838605fa08ec03f023949b626f926ca2031d7488052c581ce01da6f2c0d51bc9424602e9090a58713242f3446d854e11b2632c4e318c90ede14d83b6a45300ec9144a2d8b9628b26b8c7651ae146ae0e291aaa32b0dbc8ca518d8e464632636c1c918d92a1606b8a84a1030ac484048d98d2a23625a5c0d71695226e151889a8bd3072c2f448978062225a8a3c5c9228d4ae62e392b8a4f7170c93d52a183f24a82937c4c724dd) (ReplayFast.packedGroup 6 0x212492283f516f51be65f68ab115ce4914102884b109e21cc407862f0df20c1c08a899090eb1414299818d030a05bc1ce85cd0eaa280434f8b03270a023443a8bb5248a211c42c8883183622be3bb8b8e9107146c8ec85a490eb22bc60445058a6606341ce850510ea220c5cf8c1f16ee2f82441c6110a6605bc1ce851b17ea17644af8c1f0b4a216c424924507e61ddc5b588830e6e4ba2441cb0111062b024afc777144521d643a8b8d182921d65138be5155a300456f83f50a2e081443a45058a6606340c2816f073a17343aa8a010d3e4e146168a27160614144af8c1f16ef1ddc5bb495f8eee2e02282c39d0bb2146c2828c1f12bd2c0e96c850d0bf2078c06684e5272514162ec87770a3614145814b8d8eee2e32513c777144d30b6299818d14ce2fd61ce8a5b183e2942299c39d0b9a22441c8933313124d9c1b9831a813314cc04c4b91873a06146194099873a1d545c88f4d0a0e1a549c691f916ce2e9404c85a3261e1ddc54b8b930bb206a4102935b11220e446a081df211d2d9e34a8b6697231d5455a8f4d0d2a47e4575820516ce2e9434a875523f24e340d48b90974b1a542839089032213746604b9195d6303c554839d11224ccc00e89970266045465d4b678b9a0e740c68b670722429c0f185ed0bde373258cd1eb107d25de39992e888ff0e740c6939f07220ef41df847e915f2fd458c89770e63176428d93888a671d541ce85cd27022ea44578755073a17349c08c2d0a3214cc39987371a3a454c5c8877716e21cc45d24b9197ae1cc461e4533985a14642cf8755073a17349c0871f26f205bc974915314fe1ddc5c88b710bb20fcc29985a4a2a71df43ba915316e9347628c859f0b9a0e7428092ed0baa074c6bd85f902de06a426e85a50976347442d515387e6197c8a94c2d8eaa0e742e69381170d2e6606085f8915f1d541ce85cd270230b445783bd077e11fc5cc4c2d873a17343aa939f27022e665cc87770efa30b25cccb9d0eea2e6223fc39d26b6078c067847f0bda4ae29cfc39d031a4e760f08d7a961f0fcc5dc495f8b4a216c424924507e62c3c9c4895e8e630fcc32a91528a0b1cc4282813d12a5142628484f9019d214e38d8852a73317442a450d983e243622fac39d0eaa063429293990bea4ccc853873d0e4a07f29c1d38306012f4e1028bd31da54e6e372910aa4eb1ce438e88858c3a49d22fac5f527311bee37d85a48beb2aa41ce818d0a4a33ac2e38391266616f42fb85f5077a0074015848b110a39529ccc39d031a4e64675535f92824d7c8ca8acaa73317dc6bd49e993d22b729cbced308de21b442c85a6a72b162c68d5393a4ca1bca9c8c8250f394e3e06e86df053e442a9c6c69523594e263989388a22b146488a538ba21e14e29bed37d1da54db69b68806a71304f428252f1840a27d294bd2f1252d445608a857f22294e0e4058ed28a0b14142d25365a5e23b4a43ac875252d4d461b9938296471e0442a85e095530e74013935093130e749b2435f95522c8c1af898891070b9c39888829b3b36740aa8027270f0bf499949a580a226925efc3f317bd4e1639b83730e954e0e094831ca6974d2c1b4835d120d4e0634a8a008ce31844338509b8eaa426c999531d89064d3a98cd3652535214e1c28403269d18b6102862c8a0b214c2ab44f789ee14121afc35f040a4c6260fc46f07ea491460f884b02de21fc98e90a6a6ff1744094854f064201541ef841ea6f31d5499990a7004e4de29bec85910d94dee62a843aa6f300ac29681fca6ef0fd48a95367803a009c9b35111809604ca396c11522211bf639685170df94dd6293905ca6e7041c0aa537189ba2d529b7c5270e394db642c85a4a6d70e74177935b00594da6245801f26cf04cc764536583a235ee8538d7b07214d8e26e848aa55f184c31c4fd78d2647ea7dfc6930c793b2695781bc9b6f0074015841c86cf1c843098db686cb27dc1b283669bcb3f5c7648fbf007637929b0c96906d22dca9afc941125224b41b289349867030c619535da69e0e3a9adc08500464cca4a0d2db128228c29acc2ad01c60b729abc3910726021c9a75355810a021c1c95353873a4d3c016935183124cca9a7c2fb05fa00b29a6c085010606f29a5c90b06be280a9a4c0cd01820b724a0c36b06ba0da44a05347855a09729a2c3750e994536390914ca6870f7424553418d2628028c8c64f218f138c2194c338192077c86348af8e6e0bd41ce838f072222bc0c2818923212fb661983f517d94cfe3aa802d05f649da99ec3dd091d214e429885aa677012c05152e78d2e27725e6c4d325ce122a40cc755179906e63b186ec8323026c3918755011206442e481b916aa123c06680cb005600a400f83e907ba20642a6839d034e1da434b825d160e431a99cc029003e04b299ac73b0c3e1c72999d0a707220adc12e5315827a081479849e9840a27a20dcc5cf0d2a1c8c8d681b8979b0bd48c641b993ba1a545e681b910df032c999474590de1d128e8c50d2569064604d927b0a3e170c8e885b903224cd434a9314a66f1ce438e5335a666122c015801f10314cce06081e4a6631cec93b532f80aa01442a6532d8d261bb2995c3c9071d4c9617a8396a2f71dec56b5153a2f621d68a9887493c708144f1409b813642ba8d8c70f0e952ed61fa83f3176946b63aa91ac979b)))) (q (q (ReplayFast.packedGroup 6 0x2a5c17a837905f6049c10f92db1f26081428282fd073a067c3aa837f087a0ffc84e848b1fea17d436b850d1fee069c0d9921f098e3dac7668f451bc2035c24b87d3108a13ba2fac7230b9a2642282c8530ef622f2237c71b070a06345c9438b830a1cfc54b808d0e460e74282938d07161cc430887730ef619cc2d18a9916fe1ca4102846f1f3a22443a285f506f24b6c7fa474582de1c8c9c68b7f0b9a2e540d3851b0a9e414c1f6937c8e534dc40c846118e6202343918505271a061439f85950b121dcc3bd867312ba2e545bf8b750c220db439486610e8a45d2316c73f25b61dcc3bd8673161a2a645ba82e70cc218b2398c1850e7e2a5c98745f58e460e74893851d0be914562e684090a0243942a785210b9a18340d99097097514167938185952e023439185cd030a26249c685050e360b9438782fb05ea15242a3810f024e0fb49a2821f06f24d7c7c98a9f13863fd428a8731155e0814572473188de2b745e98aaa8a2b06342de4505811a1c8c1ce8505224e147428a85f58e7a069c84d4515811a141454391268a0b02343918989271a0e2c55487550b9a0e743b48185152e07840a987310ce64c3c30885f5131e2ad4948854f170a14541f6816f0c5e21b442c85a30a0a16942ea91d0956b078436b839d033e0dfc0d981a711220e449998f631d763ccc1de802b1bc22c3c24787d31f3e3e7442280d7092e42124c7c723271a0e2c55481e102a61d542e6839d0ed22a1c1bc935f2522153c7c9852100aa123c20f821f23a207c42fc84e5131d2a9e136926a931326247a6438b873a147c0c6933300560e2a543c39d03c2069c6bd49e98dbe1e3a4f1c39d031a49ec5c88d7a9313061454b87310e1e0bd49a24731830a462404685cd030a0e4e59681a72459061654b808d0e4616542c48597171e4e340c28393261e17d417a8b85031a19cc0b78b028a0b168c2828bd917e20fc49be90528727061404681a7072514162d187770a090e4e29f839d05ea1c8c2ca9333213600ac947438b8b9a49ec171cd770b7906163aa85cd011a1c8c1ce8b8f0ed24e342cb8a970b1216549af81850e360b941c589890a9a0fb4171930b072605bc39893830ce51cc61028aa715562ad45438731124d0e4e2e6839d07262dec0de42e3831a0b8a4c4c38b030a0bec5c7839d034e182c95e83928717061417d871b152e02342cb935f06f20e742c48d9d0b9a1c8c5c7938d06fe2e7c1c4838b03c218046c6927b03220ac415f82bb171a067c09381b3043e27a45734185873a2a5c04685950b12165c5c78723271a26245c2930b0bea19cc0c2838f26b64d7c1bc8d9d03c6182c0d489e3003a4af24f1c5cd033e01cc4f1904b26a60f6c2a649e3805607c420f8eb91de63cc47c88f8d1c76056c5a54185831a06149af8379071a0f2406682bf16aa08645bb4989873a26240d383908beb278c10285f49313023454b859726be0de43918b8f271a0dfc4c48185031a0e341e480cd05620afc15d8b5516d619ca5d2c77715d52e365c681bc973f02fc05e83c897271c6c7e2931d0b792e3e04685971e992e36854854c96d7067c0d7821913d32ddc4f48b6a965b0e749ce498f86f24d7c7a290011fea3f043378b2d183204f44c74b858b9a0e74999801d1d912dee02790a9083e02fc9934a9f953e081456949e993d211bc5274b779f0a3e5c3378f8e96e30f6c21b4b6b9f5607a46f24b0f89fe144472a4ae7955e2b945968c19262a263a4f1c9e315952a5e443808d0e462a5c9c687550b9a0e743b482ef02520c84448818d030a2b9c948870d26fe43c48e84ae7811a2a5c5738595073a339409482ef064222440c68723271a4d440b782030ce62c0e2d185050eee2a02282cb9316fa2ecc5b985d90a092b9e3aa8723073a4e341778129063a1c8c57392910e1a4dfc870837a9603198432e8a40952f023420a82ef073a4d447a6441585de0e740948321112206340c28aa919ca1c8c2e687550ed21a7c58092910a9e2a5c29084150bf24dac06681f126552c06177839d02520c74573c59706f52a5e2a784af0c1922be28c85171825220e09e8f44811b221c04648498e76193a046c08d15ce2124580487187ea2c3a424c707271a0bd41778a971e564c3c45785a31106081442483f510e122be5578beb18522cb45d583f5115d2c060468f4d15cf0bd4177870f15630dd43a54aad8e1e433254bc2ef05fa1c6c2e6839d031a34442de85ed26d1257e00c813326990c1608a8304915f4bcc88792448df32f5c3bb8b708a67166c9a2408d811a37dc339808d0a6637dc4af88af073a1be24c8c69f0ed11be637c85a3183e1ddc5be495f811a23b66fb85a8915f17ac6754533811a37dc339853311072a5c2fac777156914ce2fa85a91e9a1a549c6875523f22e942d1930f040a14cc42483f310ff2f6443ac77716e521269b292448a670e742c78d3f0352224204cc37522ad023604c808d0a651be66178c1f17e114ce1ce85a90a66168c3398c1f10e114ce339839d031a429c2998d7b10921be42d44849873a17340c6936726651be61ce818d0722429c15b9333003a22449ad872506360cec84d8515073a17340c68ec9021e08f429a884b10fe23b423492b90bda33ea299c5cd019617bc68692b88a0b0fc49cb408d8a6605bc0c6850510ea02345c286f9115e14642ec85a510b6) (q (ReplayFast.packedGroup 6 0xb4634a869d05b505f606e817c80171b7c06e866f054a131c03e800b05a220843bb86b680171fec964800b0485005e1ea8041002d410e0d7819690c30164430502b892a499a813c1c90aa62d9a800c3e3215e372430d843a9ffb021c15a80ce9feb11545454b49888e12645a44fc5820648fa3dbc0330f6d3f060e081429f3f19f49664f9d81ca134c25280a5003e12227cbc0d900d13e4e3cb806687f320a41fc4f918e360e427c7c67d09153e3628b85549f131c6438583549f0b1c8c38e853f064133a61cd8ce89eff192c4c74f6b8b964bb21dbc329076d2f863458be08c2302843084f638d3a4b4a7a2c67d25dd3cce06a922893db17044f64b8787322e1a6bac5c31ae93cc607d91c89e5742bc0384f0787d2467a112c05d04490f6602d83d8913f0aac44f492f81024492402c05b100912f6089892e897712f43b184ba9de7110c01b80669d9b1fac3cb8065000a08a275dc053217204ba75cc04500e5397608b92109cab0e7c3b44e3b80a610726f2d0df218648426f0c519022614d486a90de9b3b0acc83a4d8da4c61bb26bbcb851e0e39740ad8f449a3b2e4c16e4d0d810602242604ceb829a2b9c2b64ce5829a0d52669c993150d322e36286f298671f348c091a6985b037c0534c298eee237246fc7730ef6237a60fc5190a7124e61d58938983b077c1e349678832259a60dc1d121d5306696a864f182b1af43628262982707348794c0b80a604ca604c2f921e52b965728bb297f700b40c4935697f31cf49b74bf585260a5416a8262955708545554bed834e4c62378c6c117261bc24f6c5eb1afd1eb63e089ed0f592fae1be8f8897cb101c290854c97c31af43414bd3a6461bca5e4c73920b52e9e5d39004978746f43794b7781122dda5e0c1df07212ed63a98993173d2eae3e0807116821ec25d4c0bb018a0b625d3d0270ee240aa55cc3a715712e7e292918a973310542194b93855a0acc3414b9183aa054a5c7d12f17912e36349863693db44a44f682690f792a1601e8a8484c307c41304b8785de0c725c2d25902ce05747154b8183ae43ca5bfc02719a52dee02a863496ef0f740164b6b85d244525b3c0f502852d063a8911724052cb697d8070961f0fa42444b0d86aa0d440ed815296171c8455a8721150e4dd2581c469103d2bee05e8b9895570e845554af3857608d2577c2bf0da92b9e27084348307060c0e7810c95cb2da41d38b3295930bb42fa4ab585da462a559c3811211228e1b789208beb228c1a7418b8b8e062a171c5290219062e295818b05c6171c2fa85b90916062c84e4aaf8eaa0e742b84aaba0ba270c55549738e76264c38e47458e8a25ca555c11f06392aa61d58aee953f00cc03348538ef6214a54dca11143e0e9c519499193224a7c5014a9997120eac5a94a9786aa2a56083871c950f1cf482d49f78c6e1c6418d49e3823e00b24e1c2f105e600b24b3c3a1080e259a4c9c2f713251ff645787730ff9265682390150ee2410a4c9c2f9005926461d683b31425263e15e8234931343a403849839fa240541c08f7e85970aa4165497980ba48224b3c12912cd25ce5a083b3161525a6191832105da0dea4b3d16106420bc4016495f9ffa1dc47f54959a0ee1cdc1ba49558e7a14a417c871c924b1744825802d02421522491c0a1229122f638d8350915f22f44578a80917b25745d9836d159922be1b589fe91230eac1d68af290fb0e9c4a6486d86d227fa429c95d022a2e2a3feca31232a247a3a2c3ad07562bea39fd34b13ee27e41b189048e631734500472981fe040438e46738d221d443b4467185f20d42308c5d3191517d62e385b682ff07b40bf436586ca4d7a2b8c5cd0ed10d9696d836488ff17d423f857f0ae226122facbfb12fa15e45df45058bea14142bf857112a917d65c08b6d0af2254a282c94f0aea2dba23fcbc50aea25aa237c2ad05b9095615982dc830b02342b785cd073a061417a935b08fe141434a85070c1a078c23781a9214e4ccc1c88255151e433c37845338a661df43bb89948a6725643ba895c8a0b14147a6447f85ea11fa28ac57b12f11416046856f23120612251c5f50a0a15fc2ba8bc288fb302c4c9857518390616046856f0b9a0e740c286950a0e4e34306870703c22d9c6bd81a908df12fc660847d212d0e4e1c9857d0b02248a1c9ca9b0b0624921c2c57d0b0625ca17ec02112bd06160c28f4c85f7128c3b44185830a09be13787770eea2a52137cab30efa2a620c2c185011a09bc04c856f073a17343aa8a0108de0e4c38d82fb05fa0e142a38403095e42743068b910bf10e4e2b785cd072511be2e6846f13c50d7e6be851484df061404c8185011a2ea45c38611073a1734280853325da1c3c39981e10baa2cb423f816f035217e406684dd079212ec1c783ed047a2b241028ed310da21dc42c887d0ffa203c338826f0ce60d7c45785a48ce70b2435286a3174d18b64cb857f17b1105639c864e830b023420a81850c223d34046856f220d18465c386110c5a15c44c2877712a918b64b3877512d518462bf857517821dd45e245f597f225ec2bc8bbc8a0b25a42b88982830b02342b78501030a0e2e6fb8f4c830b0bbc2e6839d03c22a1c6bd8321031a061406685f90c1906161e48ce7254902360c2838b05ea1cc4316808d030a0e2c2e6871b0c22151c2a487310e7e) (ReplayFast.packedGroup 6 0x11440df8325279e2f0421e8551029e4f1c6788787028d2d3e9e8845105aa237c36e84d5279e2f0421e82d704ca2d3c0eb93c719e21e1c67a88b91a252e569e8845105aa1ba49e7843d0e421c8c1328b95277e37725cac03101a601ec02c88df0dba06fc3908723099e37041da92c90926208420d8dd51b7217fc6eb889f0ee22e526e0c7070e3e1c941558db91b8249cc2b093d386fa34a29e8d0d1279e2f0421e87210e061d8439182d50d2e09946ed8df118f64f2c20d8d21210a1ba402c8493093e007400c802f00aa32b47018de70d021b7414980d3099e098c0df83b5077e0aac6e353cf8e3e1c941be93cf08921c7c39287fd1b654f3e8688c638e3e1c941be87fd18c54f362528da6a7971c7c392837706ca36ca52bcbc1037e1544842888f18d6376c2288dd50ac24f1c6788787028e0c9452b53c98056007c8804cf58062034c39087230836124c1e887a123b60192678c7210e4633d49df8cf0a78f1c7c39293cd06fa1ff4676478788a22f0421e871f0e464f249e3908519e237542ce8265087a1efc8e593cb08a22f043c393cd8e3e1c940b0837d1b5a182c6d453cb8e421c8c6ed841b210a124c1e88cac8f0f1f1443387bf0f0e2f0421e826508a24f249e38275050642146b98d351ba6375401a81eb0dd215741048ddd1bae195444f81d11b714f2685087972207034c88153c78e421c8c64e8ca3277f141c20d50d1887a0b5c03b4bc1887a2f042208443277e31ea5e0c43d1782223c8428ddb089e31aa842c04f1a412f0634b84e70dda10f43af87210e0e1d84391872505ae0b54868841b210a12fc149867d07ba137c68f8421003a2f04131531f8cfa1c0c37f87070ec21c9427183db1a42033c8df801d18322f065e08190a1a310f46ed844f00ee31aa842c75f0e421c8c20d8055097e0f742104dd1854a374249dc7330d7a42121cac39503ae0e3a49cc939127526be868931f135d2e56538865514892d5e11a83588a0b23ec3bb890088ff11fc3bb850495530eb45544b1d96ae2c741d38b94a78b1ddc51453c38d162e4c36086eea78303a403c53bf81d201da9decd5d0835129e25385ab24b14eee00e802b08414ee6485877712414ede28e9336a69b04a41d085d1269914d628c81130a6930a600c80230439237e46f8c28a0b3113c2248f129de309ac1348ef09853031c0128c291bee10cc4bb843a9c731a7482c4e0d8466193a705c3a10b9a4d32595c0c50186022459587d124b938267058e391c12099c7064e3984d209ac71c4c29985223c29dace8f0c523a6a722c5c10b7938de2a184209a7b021c04283991a79382e7058e3704da39129d9c0c7018a200436a4d0b8d32342a9d8cd69184612fa9d7c6990c694eb634b8a00a7570e6c13a82b1214e075c0674a8d810e022454653a98526038c05241b9837218329d3d24307a14e863bb8996a73f1124227939f1ba502ae07380aa927f110c9d049298e461c9447bc929127e045c47b53a581ea07240a152cf81b603646c84917a5ea193a429c0f5028905ae429891702d61c7c392837d1b65214e429871f123d214e39292cf0e461dcc42953a3894a03942698512a743376c9cfc0551a414e760f49397853608a29c9c4a908454e362588cc4a71311546ed538381b63bca9bfc1f120a5348639087231195297e27186ec94af1c7c392837906ca368a529c9d1022a26b251bc75f0eba28da48ccd9d0dd9245e48b8918946f143469089ce92ff16044bf49198e3e1c8c4898a530b02297a48bc721146e295c2be8581121a245c329842d1231295e51b871f0e4a27f408a891e946f1c8438f872314aa29643308653146e10b452b446181ba11829bec73b06b14de6348861b0d054dd612982590435316639183a318b14dc62ae87eca6df0fa42d792f8942f007450b536b8d3608448fd53698d3618da9b3c5cf0826151a669ccd3005936762728d9c978307645e053658a4a2c3a25bc72107c212dc34d90a8a6bf25a41be535b8846165420f53538e4a0df265fc1ef197d416e2e8905a985b010c6165351965a0f74038534ba24e17242c4934580a6151a865d0bb0a2e432a5f0c61b17c14d0e2e8854ca54f1474953532b8d7a3292993c725063a1d6c38e531d854e08aa45ec70d11794c660698068a62b135421c530b8b9e153a979c3f10c554bbe077860ca5db165c86652db803e01ca3f0c7e114de29f43288a74a5a729bc4fe820513e51f863f08a6d0cae29a23f0c6530cba29ca01dc03b04da1f8479952cd806a019a95cc239046a0cfc871529f804a107a93dc0310121499e07c8142a4c703e40bd525989ba46da922c41f005204b2916c0f10a2548a622a9272a41300c4033520389a64d0a8f1c01b23c547e6014801b0d1e1a3420f438385d60e0a230c29f08c1478e014841e91433a647458e8d1d22228474951d985320b4a8e8c82d0f4d11960758464a38f0e8c3488730a37b07dc15a8232a33f03a415782e09723040c5c85195808a04ca8c5c4db07c610ea8bac641238e1fbc43d8664a2a70f749b1514389a21aea894c0fb02a944960ed8156a22f045c8a1511581b2478c03443b980aa0ee410f5107898e13ba874c399064143562e4850d25510fae38b85b90b7a0fac9b150c389ba122284dc71b0e1e15b2847c5cf0985421630d864ea0b7412c2a3505380aa2dda3fdc1cd0329))) (q (ReplayFast.packedGroup 6 0x154c0e88daf0f0f1384494417991e605e216ac7210e4a07bc10e41798e461c948ca409b8e3e1c941be817904ea020c04d88f30e3e1c8c39282d705aa444448287fd1ade295c67686d7160e1e1c28688e28f0f056c3af8da901b61e1c83a860c960f056c01a86d7098a13fc6d480db17821e1c6d64a579ade020c02c846b039e13140f284ff033e06a46d48d0f160e036c07b8b4e8f0f01643008daf0992295c3c8883d0f0e124c2784a579b5e072403f886b05460a946cf8db509c64202471c7210e46141c6d9841b2162368a3c3c7210e464b34779843d0836368a1d8c71f0e4a1ff20bcc3950f0e0ec416b8265112e067c38f87230e4a0df43fe813102f224121d8c3b101b61e1c04d803505ae09941ca8a570122238c3d04a578e4a1c7c3fe837d0e46067c0f28131120a056c0e78cec87631e1c04d80350e3e1c8c392826514ae0df43fe83951b52034c98c8793239602440cf81310762241252bc7870e3e1c8c39282d704ca0df43fe8395112e067c52b81311209295e64b8897033e05e60d08ae91a1d026e3c3817901360e52281c0550845026e04d8179065e09c49e487210e4a30a447982d705aa099436b8a570a06126c3cac71f0e4a1e52281c0db0e3e1c8c39290bf07a21e9c1be87fd1bd2140a52bc0db0e421c7c391872500aa108c24990bf07a21e9c1be87fd1816140e482884502b613bc67684c508d5026e0bc832f04e24f2447987210e461a5c1328cbb0136295c02a843d0846124c2818ca31857034c85f409b8f0e05e4197827127921c843928c290ebe1c0c38282d50d2e026c65186e90d0630ac64f84d325f21b740e681d30b7130ae3748cb104e21a5c3818683191e1c843928c2905aa19bc36e8cb10ebe1c140e681d103a6321c2dc8c9919521dc42d08c2a813723cc1978cbb04ca034c04d90be99771c7c391872506fa1ff46f489051b520ec60b4860b1b59026e0bc809b072b1c7c392837d0ffa325a04dc49302f20cbc13893c911e61c7c39282650762026c1ca84990f2b0df43fe8da2872b1c7c392837d0ffa369204dc75f0e3e1c8c392870526c6123c7008395013616e40cf8c7f112e33440b3837d1b510ec601882710e061a5c132866d17c21a0c85586e91ab635e40f682a104861e5498c439589164d8c24780cb013606542dc432f8e3e1c941be87fd1a5d05e6141832f02f210f422190851a6905e61978395050609d4693807f05ae0b5434b8cf5033e06a40d98d05197600cc07b84e70106016437684e31b3a01a466c846b210235043c881bf19c634c4264916d017221ac0bc815b0762050267ac32f072a0a0c13a8d2700fe020c02c88f30e461c9416a86970dae344c65d803319ea007404f804f1a6a34dc2718d9d1efe33646a08d2300d206fc26482a1221134de69387030d06351c6d384cb1a6e0f546784cf585ae029419784e7072a0a0c04188f30d2e1b5c67a86ed099236746a04d13809604d267ac7230e4a124c05084ef026a210465d91db006601a2637c04f0e421c8c6374cf1892a29e4337883f23d611da197c28304ea1c0c16a86971a761ba43418d47050609d469380830ebe1c1c3b08705065d0e5614182751a4e020c3af87030e0e1d8438282d50d2e036c69d86e90d06351c197c4d50dba4f344619081039a0e5469b85b71a8234c41978d04993b014c09a4c6f87ba4e4a53cc495220d297e154930c92531c843b0872505ae1a5c6808d1f010630a414948f38e3e1c941be87250e3e1ff44798a790036008416b89291a02297c06d80d31b52325c27d81b30149297e01089291a0223cc53c87250e424a8c697803504ca00a400d84c50e421c8c39286d7026231bc0cf8c9709fe02446d487a7108a13cc21e84430842368a494ca790e4a1c849518d2f006a23cc07d8ced0042009c37f87070e460b5413280cb0262067c84081b306a6367c64b823301a602446a887a1065a1e1494348f38042009c37f87070e3e1c9438282d705aa0df43fe890519e232740868ced11e6033c0c181d706a6367c1198929065a3542479c7250e3e1ff41be88f31b5a182c52f4c9d8206073c0108d01098a1c9438f87fd06fa343c53c88f31b5a182c6d480db00b203cc3af876105ae0b5464e4cf194f21c9438f87fd06fa24144798dad0c1636a406d805901e600843af876105ae0b540ad8ced020611ac0e78d0f098a32760f2819f037a09d46b78b07169f20dc6cf4a5f8d2e297a488c71f0e4a0ddc1b28dac920b1c7c392837d0ffa331a479ca790e4a0084383871f0e461c1416b82d50d2e2d3c27f80cf03060df43fe8cc702d22414488811711e52d3e2b780f30052006c010875f0c1a41d40e984dd169d2f0606d844d09e62e569468066969f1c8438f87230e4a0df43fe81e51b52331c0cf892301b605a43db84231b4529e600d82d714f129762b98a5c94f301bc6314a6ba45e13ba52bc7210ec21c8c14993c926511e1e9e7843d0e061bfc38f872505aa295c374878706ee0d946d18d2120ce00747064a57a7a2237c86893cf178210f43af87210ec21c8c16b82d50d2e1bb46388dd3273e106c8428293263e12fa3c3d3d111be4f3c21e87210e061c7c16a86970dd21b743c38275210a295c3418d731bba1fb46e7866f14d6198453c4787a1a2318c16a88df0dba0c949e7843d0f0e49cc3f68c9d1b9e2d3c5ca4787a7a2) (q (ReplayFast.packedGroup 6 0xf6c22c80490842449c21b4c6d81ce074446f82bb019e138c26a92650dda467a572c4e301ce021c8b982b91d32033c23582a703a607347458ea31d1a0cb46e18c6d0f8a448490d8ae498db469c63685511d42117c851801f218d0a3e46f8641051e3a9a6d7c6db1d4936b63018ea29b4b0ad4749807f055e3a5415e8ea700b60a5c06680c901ba132c36f92c924a620848a586b50d7219bc3b88e9d1d4617e42cf85b31d1a370c1c0818095833a9c36f84cb01ba18fc14b80cd0aa210b45608e8b00b6071c6cf8e91056a191c749909910ce1ad435c866f0ee23a7475185eb1b91367e0e3805b065a35e48d291dd0f0a00441164d79801a003c7844ac1885e2b026b9c1ed065a35be116913d234d350675380cd09a2133c7518e9d085e350430d85eb1bf535062f590ae8597133c1654a95820a2a5269bcc831902131c2648e9d1d46250c8c54d3182a23a2a697c29904ce234491d46458576320c64080270212191438e8a870e7208ea322c0270576191411a4d27a2da41441928347066e3a2c74b8161028d348e2648c4a9a233a8474b874d02da1d0c48f4d0f8ad23a8a682ce450bf133d63208ea499db03a40674ce380fe0a8c8d24cc7815e02d426384c909963a747518ea70112462c6ce83431d2932ee89a822a996302bc05a8df501da131c26484cb1d2a3a747518ea70686462a654c3e320bd327e1ef8dbc9933320c640929300ca3a3c01781ef006e00b41ef8e9a992f1b9475247c381ce1f0a647ce931d1e3a54145826713d5321e0e8925c98c7036c0344c4b81ba1b942794bdb879a47625c5c71b0e1a320c640863f26f52df626e936e969f116403c4afb80fe481a4d8c49f240523560e98ea290f7237c54746b38b6642ba334c0ad0c8246bc3f788210cd219bc46a8e9c8cd31b6c320829b15221acc2688ea303be19a40f68e93056e26c41158325079119a636d8641053608a43f7878510f6200c334877b05a526c63f7887b0ee619a23f2c6db0c820a6c1c4807f00fa003c7498e8d136208a41c682b704ca1fbc12f88210cda1ad21c4c29b00ba1f9490b92412216079c0f688671d1e099474986b5070e364c452866d07124cca52fc641076e297a46ac1bf016a16ac2738df50b6b136c36d86410536373474981ed235e26c43f7915904ce20843c88e8f0d6a19b46d3849f1d3632ac46a8e068b571b6c32080b5037e0a6c74f84db07c616d44218e990b56373474991af0fde2114410817d0d6a124c336848a9087072c0e18ea30b663a322dac3e309b61b6c83792f9092619b42778a9110ce210a2d5ce9f07c61b6c32080b5037e237c14d8c83190216d474681c1038a3a2c75185690b5e16ac8c5815302ae006c19289730456186c3f783eb108a124c0be45b58c8202d42d985b51d460724745810315f6423474991af16621fba57dcd11225d230e74f863f05360edc98684cb09923a9c1a18ea2876f00040078c4a868718fc0e984e10c963a44752829b11be2df446180cf1d3e039c703844f081a3a741a183b6881b0204263930c86873a9474f80e71c0e113c3258e910c7e074c6418c8106863a6457d8e8b081a0cb474d931d226a32aa57dc427085a237c321863f169e0c9498e91590f2201a40178153020e25ca1a1c42d01ce074c6418c810c022bec23385af081a31841a18156876f13840e988df16fa033c0738e070c963a4414d8c8319024dc43f685690ac63a2c5838dff18c20edc89c8e991bde3a5a5becea50c963a4414d863f057e0ae43648e991d2601fc0f691af0fca1fbc3c2884510062df43018e9f0dca131c1678e9d04ce4dc43f68e8f0ad244ac5838e0696fb10f43018e9f0dca131c27a8e9d0926369a5a6c1c71d1615a45c8440d87b6192c32186491d16320c640840d26c64674336867d169a2282206c64b1d223a9446f8d9d1d2a0a6c321864919063204249849f1d3e03743728b4d1d32071c2064b4d83a60afc1e483c705ea1c742d790f0881b02243258e91255a0f740e984dd1906320474c8b4d1d1a16cc8ce92f9081a1b2458380cf01ce381a5a6ce990c963a4495683dd03a6320c640816f16fa15a42068b4f26c61af433e8e93264a0e045a64b7d960e381c5afc04901ce208a206ca8b0c860f74044840d081210b45a78973020e16bc2964b4f82b246640828c60960f3a2c6ff8b5e95cb44ac7474ad19c0a055a560c2ab099610cc21a85510ad218fc75187710396295e35c92c310aa222a1b5c36b14ae0db41b48b7c94af2b041b78ad292db2e2c5a18b9d1bc2271a2afc55f0ab61c724a1c5630ace438a43ec93910fa257249cc939128525463a28ae492630f84051489b913648648d34929925209ac1338eac92533aa41348f2e922326bc4be48f38ad61c72471c9931a511e560a787878e7a15b21b5c97112620dac4a844659c9e3c4a1cac3951e32126474f43958936125474e437781b6470453c4179864e497204dc09b18c61d7c390871f0e4a1a5c471837706ca05e44888463225611940bb832f072a1e549e58da9098618a424d8a4c82f31c9438f88e306ca0ddc2488ced02f2331c0b585531b5e074c3c348e38e3e1c941be81790ebe1c8439187250d2e0ec466387a51a5e238c6d6846308ca05dc1ca87951b6636a4261862909362f6c4b6811515a1238e0bc83b1198e23cc0b5855123921bfc3838ced06a6) (ReplayFast.packedGroup 6 0x94c63b821f1565370e6e082971173009c119452b9b820a5c01382331b82370c75382a51d264b541558e99071a3a34014802100364d3c1bf80f302720c941a383371d16043474b852b21e242bc7518e9d23561f348c088b902c230926e1c4e31b820a5c9424dc19d220a9c74c829b1d2a00848408e910552138c75348d191a246aa6dec4df0cf2424a568c1391d4237fc0b68e9706722b426a1c13902a52ede32082a904521fbc4228bb6991f132c2678e9f1a863a7263bc5f708ee019a5c5c4cb0556469246ac4c910f3312c7524865898e13b241fc139079111b615991f281d703ac03b41f9865a4a2498e413983f2381c09c843d08d907e609c81f91d3e11de2278ea4827307e474f81390992235209cc1f91d3e17dc23b81391d2206fc43c81cd03a2381c7468e9900fa0a9c98645f781b6309223bc63f02723a4406580c910ca381c63b84591d4a3a6c3208ea7171607e474f81391d2201740df84772316154441f878110d6215441e84ed092641bc2cf85f70bc23a8a41fc3e302723a4415382a11d323a4c0eb81df24d911de0fc8e9f02723a4402e81bf01923a741ca83d509da210441f883d105247ac435902b08ee0a8414d8e8f0cda3a4c74a81f104e2097263bc0cb017a4b6c21a48658c7e06fc0658c7710ca10d46b483db1d3a3a6c040803710c131de09c8c771d21219631f8dc11d4221947528dbd0002323a6e0c1391d2206fc06580c908ae3a9474d8db9006e3a9c4308b8b80fe02047498e9d0cfa1b520fcc1f9184911b605e807683f33a9409c8e91039e07340e88e8b1d1a3a641968dc103f211b43e290a1000a44843cb8b8b0c7e4c726e0c60b10c931de1538c769b7b04e474881d31d461144036879123b645b48488e9903b6075c7458e8d0aa6370c7e04c8f90ca04e4748805d037e45ac03e8e8d03aa075c6474db98552297a6dac1fd04c533b630d867d0c9d323e5838e9898ef074474c489f889e227a636c7630de9317606c8c258cd6381a169c29f05a52e2e032806b01b6112474f85b5a0ce3a6a0fcc1cf039a3a2c45c8e8c8273073c33581f91d4e3a2c70381390b691ae62288ea483f33dfc05e801d00de381c46a81ef1d1e00d40fb8e9300fe07e40df80bd039a074474683971d320e0415186b918ba3a9474f89e1889e036c44fc4c910c11ae67498e8f1d2a0a2c13389e08b6b074474c81d31d46073474680c9113e08d41198f7f0c7e0c9475388b909a20aac3e285b510ce036435c489f83a23a640e68e8d03f207dc44f8e92956700d47474a9188be492c039489f872e2aca432c1cf1bfd1e2e2e4854c82733a940e78e8b1bfe058474b882101921e2c74881391d160cf42b088649043134426584cf1d463a7c74e845b26e11e2e320878b039e3a2a3c5c2a9037e07340e981d11d1a3a8c74c807d065a08ac1eb87ef01b2208435cc89f1d2904e60e88e9903a63a8c3b881611d2e04e46ff805b0d72036c0318e9f08b6291235cc1d11d320aac0e98ea309a20734746807d037e4b244108ea503a23a6415581d31d461dc426880bd01921e2c35c86d70db60b8474a478b819603246418c810c7e08d495092b903f6157c5c54669a37a01fc74942d38db60b4a2dac0f900fa06fc064878a851f237c0678dcd052e0aec1588e931d223a5403f81ed051e08a406c91d30fde19a4410844f15223a7c33785b51d392ede26284d51d3e113c06d84f294af138c21d488b81da3a52432c233004e05523e1c0ed08d51d3636c84f28e87131c1ea84768d9f0af427186ce8cd721e46418c810cd6073c3a18e95055e49723a1c2c30cd621e4248833d1d2e19ac43c8ea501ce2edc248908300ee3a841a6801d08ba1d0c3a68f7f1d3e1bcc75386d914f919ae752887901ce19ac75181d311be138406782bd1d4e4bd474a86db1ffa3a4c89580771d1e0a2c22e82670de627c2335ce8b14ae222c31f88790cd63a647538771038e039c5db8ea10aa631b43e1886525863a7c22e92db20c51f0e43c90b51d26295c75384d10cd63a643b88ea510ce1f0c26a84db1d3e3a7436c8dd08f87219c1e28879216a3a4c03f8a571d4e13443358e990ee20aac0e3805b1d4a237c07387c325ea08dc74a83250db646a435b8dd1047e3a749c783e320c63a7a52bc8790f863dfa445cea709a221e43358e990ee20aac74581c71d4a2edc750855318da222c26a8e9f0db2295a445c4d110f219ac74c877105563a9446f80e725ea3a5436d86b9184a222a636c87901ce03243e1823514c210b403b48799d223a9407388791d4e31b474a87a500ee01bc747843d00924ed48ba86d908ba3a7a636cea50db6039c03b912b087a1164572ce8f276a45d243cce911d4a039c43c8e9515ca3a4c03b912b08b2117474793b505163a7c1338c8f0dca18f434989f0976f039c44d487981ce21e444dc45f00ed21e67488879064a3a8446f8d9d1d460acc07390cf04ca138c572908119da11ac7498e99039a3a2c0f68e8d0aa6226a43ccea111be367475182b309223a2c2a990cf04ca138c572908119da3a4c74c81cd03da0cb444d8e8c8cd73a9443c866b1d2d21e615d833723aa420a335c0e703a2237c15d80cf09aa3a7c2718ea70db2136c74e84c518da3a5437980dd0cd63a84231845f1d3612ec7278441176d19ae3a1844b09e6210443c866b18ee189c31f90f7276a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c748832d07b23a8c0f68029059610ec2a891dd234e11c460842cb8c7e0b2c1a18ea68f9b138426d8ea30b423a72171c07f043e05fc74581c700b608f40b782e30f02428484c88670052009c3268ea70cf218fc3238dc91d4a3a7436d866f0d6919e60bf8e8b038e087c0798029004e10ec2a891dd0ccb0c9411b464d857a192c32642e382fe00a401384c50cca378c32582f905c610ea332c4c51d4e13442678ea31d3a40046e48719216511ee0bf8e8b038e08f403f805b043e00a43e687cf23b646043c0847b1d22199415e8ea709963a7c33c906720c63a6c3f3ce070d4332ac7524679857a3a9c2658e9f104213140bf80291a82417c2198e07087a37fc0364665898a05fc74580290042009c09c80cf0c9a192c75384cb1be9193611d843b064a15448d3447b8f9a1e140f683cb865a089a0bfc21f01e600a46418c81020604140838e8d00fa05fc1e5847b1d4e0acc15f82b9057a3a5474c8e931d2231741c0805d0c9a1fdc75188a51d3a46ac26689488c9b11ec3508ea688f705fc23d8e95055a0abc7498e910c9a1f9c332863f235d19960bf847b1d2a0abc74881031d1a0ac474c82ad1d260e040828397019a00a421d90b31d463a943b8864116c119360818e8d02fe11ec74a82b11d320ab47498381055e3a440f683cb019a087c0798029236a452c12381810cda19bc2cf92f91d3911ee0bf80cd020e041401480271906320423d8e91068e10ec0a682368b5736b474f447b98ba11ec75184d1184a0f2c0bf80cd027213dc21e8af11d4a15842b5c4511d4113de6dc8ea488f7317410f80290036009c23d84cb099e193474f8e9d0c7e15a450d8ff5195210f474d8e071d4a1b6c6558ae50f321e3443182cf0cca09945a2447b98ba30941e581031d1a01f410f817f019a00a42b4843b086618fc21e930c879705fc06680bf02063a3401080b5038a070c7518e99151e19ac753834d9c0e04e41a5c28f1d4905fe0818e8d0052008409c834d1d2211ec06780d106963a9c1e58e9d01de1f0c74a817f038a3a8c2b48433087a16ac752417f804204e423d80cf1bea0d2c75387c31d2a1b7c26580d102fe3a641a68e9102063a3403e838906963a9c1a68cf51d210f2e1a58ea7099e008409c847b019e03440bf8e99069a3a4402e81031d1a01f4082821f01e613dc0a690b307963a8c1bf81c5129246aa27bc34b1d4e133c2348021027211ec06780d102fe3a641a68e9102063a34083821f01e600a421d863f0ad63414751434b827205fc74c8107020a00a46418c810cf20d2c38e83c9029a13da1a5c13902fe0d2c74c46a19902320c082810718c119e623d817f1d32041c0828c8319023184577456b80ba01f40e283d70f020c943e788d08a570dfc8d544f78c36295a1a5c34b079111ee1a68e910a5613dc749817f1d32040c746810709c2136c2718ea30b7e3a7475381c50b4219bc23d8a628a5717dc32244f782063a3429581c509ed14ae26d81031d1a01f410f84c5069a3a4402e87810f9e138c0bf8e9901e6009c74e847b04c60dfc8d584f688f73a74262807d043e0174964819d234a476c3368d1508f6168427bc4e11d4511ee2628029003611ec23c83d509263a6c20f843d08b2115c7038ad100d905fe27b84e309ee041c0828c831902318401484f70fee13dc33c81031d1a0d347488029020a041c45c86a10f9e0e94079802719063204751817f1d3a46ac1c08e930a5619ec38e856b14ad05fe746817f11e74be424585c50b7105fe02e866d0cfa05fc74948b9990632043fb8ea3099a3a74452ca571b7a23ca3fbc56914ad1a8627b867902063a340e1834d1d22017403e8107020a087c0108139190632043c084c5019e1fdc75186a1098e3a742b48c6123151a8627b81031d1a070c03e821f069a3a4402e86790f02008409c84c50d411fde2648df48cf3008409c80d10bee033c26c8e9e89ef008409c84f701a217dc067864589aa3a7a27bcea702063a340e1834d1d22017403e821f0c8a19343c088550cf215440818e8d038600a401081390ad23a8c3b885e92586167c2d08e9f1d3a308c27b906e8cf3040c746807d043e070c1a68e9100ba193490b8867224219e47518cf50ee20e941a68e91020a040c10f80270272450c336852b1d26466c19281568cf300a45ac464d820a040c26884cf1d463a74859918a8c8b04e432287390e76055a322c63f1d4e040c74681c3074a0d34748805d020e041410f80271906320438e861b0a563a4c0f683810c8a091c3378e9d15f604140818029004204e426284d10996122c7518e9f09ee42cc50d464580fa087c07987f7236a1f3c9298181099e167c8578e9c8a57098c8e6825c869b22e40828107190632041a6871d004e191c11a43478c8e193438e421f8a5637046418c81043e3a743228ea705560d1c74c46458052009c6f1864b0cf20be4543434780420a7c74a821f1d3a136c840421f8a56370414b802708d2370c17c8ab31d320d1c10f86451d4e0a9474988a50d22329411a46458052192c52b85290c8a0432559c2f90a5637040148c8319020aac1518ea71d26192c33d8a87950e295a10fcc25052e008409c821f1d3e1354350cdf5019d087e0598dc31b820d1c745832501e60cdc74b8161028242843cb8b8708d2009c10f8f7f1d4d087e295801b004e1a841528d151d26) (ReplayFast.packedGroup 6 0x18fc0bf8e8b043e03cc014806d087a10cc2a8814321423b34748864b1d4e3a94410856a845702d40bf8e8b01e61e448b681430aa208ac6638e9e845700a426280f3016a05fc745879122da050c2a88433028a116c7508ea50aa63a8c1158e950a1e1e643c6879122b202bc2628149028a008409c80cf045a3a4432582bb1ffa3a9c74c8e9305a60e9c11e422d829218fc0a2817f1d1604e419691af1d323734749422b82fe3a2c0108139059505260bf8e8b01e600a4115843b086a15441168e9f08b611747038dff029202d40578143226e0f120a4c029045610d41168e9f08ba381c22a8e9b006e116c0bf8dff087a10ec2a88e8b01e6052475181c9028642843cb806a829308b474f822b028a05fc74580210272052474a82cb918a03c474c92f5065a3a420a4c029045610d41168e9f08ba381c752817f1d16008409c8c5d0292071c74c8df5151e0a3c753422d805208ac21a843b02fe3a2c010822d1d4615743358e071bfe0b2c05a81c71d3242041948e94877700dc2fb837709de3a74249919c8653381c2fb843d1d4a01b43728b36859700a4115843b045a3a8c2ae817f0cd6381c6ff85f7086a10f42a88e8b01e6050c850879700d908b62fb817f1d1607242648c25029300a41158435087a10ec2a8817f1d16087c0798149028636fc85080011f250526014822b086a10f421d8529028a0c940bf8e8b043e04e46ff816108ae3a5c74d8037045a3a4419681491d323a9c4308def057e01fc1e0810d071a3a4a116c027046d08ae0a2832502fe3a2c0148027019a131427084d509c608ec7518e9f1d4e3a440e485f706523a5c0a48e05086d052621e866b09ee381a0a2c17f1d16016c10f80f30052051426284e109b613542718ea31d3a3a7c75381c9010217dc96491dd108a15442a98ea1029210dc21e84571d363a9436c8a78829305142708ea302fe3a2c26281c909aa3a7c2fb821f09b63a74040805b259221142718ea70182006c21580731c0e3a94227874c828b006c0a4822b1d3e05149808e06828b08ac74f860b045a3a5462e8029029210cc29490a502fe3a842b68dff028a42843cb8ea508a201b2116c22b1d3e00a40a484350866008409c82cb01e21b742368d1f1a8108ae0148149086a18fc219817f043e17dc1158ea30aba3a843358e0708f605146ff844d1d2a1f1485083bb22421e5c7488067000a08b223dc029029210cc1158ea30aba3a840bf8145214237fc226879707b108ae2fb8029029210d431f84330a5215440bf8e8b043e03cc6418c81039213248ee807d1af23a347488109068d05260bf843d029242843cb866b1c0e08ac74883bb1d2a0f646ff845708e31a8474d43d998ba01b21e2c45b08aa37fc75292811d350eee013813905960abc1dd422b8cd6381c0a490a10f2e1f14890843d043e0b8c1158e95015e0b2a115c43d043e08ac03442e39f2e08ae0028226829310f40bf8e8b005204e46418c81078a3a640a480ad016a07240e08ea31d1a19ac084810b1c0e0b8c7488145087608ac6308df506970d2c753414582fe3a2c07985510aba37fc0a2422b85963a5410f80291906320421d863f18c208ac75387ef0dbe2cc2171c2bb05c505261e28e99087a05fc745821f01e600a4010814902821544335843b1c0e18fc6ff81611996116c74b8e9b1d3e3a9484080370bee331c74a83a50dca3a44430864b066e1bcc46643c5887a05fc745821f01e600a40e391970282154421d863f0cd6381c6ff8ccb08b63a6c74f8ea5198e00dc2fb82cb074a3a5474886e50c96218437988b2874b0edc1eb42cb82fe3a2c02d821f01e600a41d282b3055e0ac41568ea71d223a6474981c700fe0b2c8d285f71d3e0f1422d8ea50c82466c890845d0f8a381c6ff8c88878b10cc21a85510c7e465c89e919a874b008409c92ca85c7008409c80cf02fe3a2c0138c83190207240e08ea31d1a16c40848347046908f60108139047a3a541718e91074a4bf21ddcc8f1d4e192c11a43a5847a3a541718e91055e05fc74581c700fe016c10f8027098a138426d84e30f02485c7518e9d1d4e49c4433866f23521dc419286bb0c7e08ea171c17f1d16071c03f805b043e0cb417184c509c2138c3c08ea31d4e49c48d442e382fe3a2c19681ed047a3a540e3807f00b6087c0798029004204e416587f51036469412383bb0d623a9c15992ca847b05fc74581c700fe016c10f80f300520b8c74e823d1d220cb41d282cb234a131c26685aa874b131427084e321323a8c1e28ea6847b08f4746810b021205fc74581c700b6009c6418c81068e0e9406684c509c2138c11d90991d463a9c19283c5878a46a21d2cc81190608f4746810902160d1c1718e9d00fe00a4013843b086a19e42a8843d099e0e9475383251bc50b8e11e8e8d0216042403f8029004e320c64084db05c63a441a3843b086a19e42a8843d0cca0e960bf8e8b038e087c07991970f7e1f1485091b5078a1e5c1dd866b1c0e0e94123800500d10e9633686b11a5a3a9a171c4db047a3a340bf8e8b038e01fc02d821f01e600a40f6832d05961fd440d91a5048e0eec33686b3040e3a8c3f585df2142465a165d1810f0a0524474919a847b05fc74581c7074a08f4079816f08f606042cf87cd05c60b2c74e90af0cda2282165c0f302fe3a2c0e3847b0302087c03f859f0f9a)) (q (ReplayFast.packedGroup 6 0x19ac7038c5d027213140c8822d047a37fc74c8dcd1d2608fc74f82b5057a3a9c8338e9b006e01943c88ea522b219048d7423f847e3a8c0bf81491d220a6c62e866b1c0e0644116823d1d32132c2638ea71d3a022454742bd82720ad475384cf1d3a460c262817f02923a4414d8c5d0cd6381c0c8822d047a3a646e68e930c7e35048d787ed22b21e441e242b5847e3a8c0bf81491d220a6c62e866b1c0e0644116823d10f63a6211fc17f02923a4414d8c5d0cd6381c0c8822d047a3a6409c84c909a2133474f8ea71d3a0afc8c1422d847e3a8c264822c847f208475380b502fe3174956855d1d3608fc74f845b0686419211fc66b1c0e02d40bf81491d22131c2218e9d0596462a0c8c66b1c0e05fc0a48e91015e04e46418c8102a2054c19285650ac215a47508ea3099213442668e9f1d4e3a7475288df07c6460c22882b91d26081c8ac87911f2e32ac0178e9b13264cc4833413b864a02bc09c813b1a6105260c8832b057a3a9c0bf81491d3e1b7c161866b1c0e3a94379844f1481064619582bd1d4e05fc0a48e9f0dbe132c15a8e9300fe0aec74c8297018a31743358e07015e04e421e81911d1e07bc752823f1d4608dc31f842d0462056474581c71b4908fe3358e0700b202bc0e5889f10d600bc41e83d882930cac0bf8149057a3a9c6d78297056a3a4c15d8e99087a31743358e07015e08fc1bb87910ffe01b45ed8e970c161ea46ff437780fe31743358e0700b221ac166c1cb1b5908fe15e8ea709a236b20c8c07f00b200d413381eb00d21e443cc87f10f1a368491d8377059a0ea4353886a82930cac15a8e93057a3a9c0bf8c5d0cd6381c75286db02923a3c46b83770cda19bc4018e9d23b626c46558e9a829305fc19582bd1d4e3a9436d866b1c0e0aec15a8e93052e317405781ef0292414c74d844919562904287879908f61e34167823f142a4a9430181908a1f29045f08d6888f719ac70389b11d36112451f414983de05fc3358e0706560a5c06680c5015e3a740a48cab1d3601541d2c3db00590cae1958e9f0272135446f80ce865705fc16181391d4a237c067832b0cd6381c752844f02fe1b9427382c30c9610ac3798a4086ef0a641bb417f9d2a05fc75243299d320b1e1968d308477127c2894239855a0b82115c44d065108260f4803518c608243f1879882ff237c0bf863f04563a4411c82af0cd6381c11d8644845705fc46f81390c823a9c0fcc2b3058d05fe2878ea711be19ac703813908f63a44154822b1a3e033c74981f9056201fc8d78e990fd61e148ac927110aa1e442b5806d02fe3a2c6ff81c7065a20841d2456b8cd6381c22484511d363a84956882121223a8a23dc2af027211ea206d0e3046908ae15488df0cd6381c09c80cd04561b7427084db1d3e3a8c74e86d9089e10345db81c5039607b47468e991d260e3482681e91d1d08ae335822b1c0d143e09c82b308f7320c640925c88db343c74543d9805a0ebe1ed83e31d363a742208a7886ef099c1674371815e350a195ce950dca317427184db1d4e3a7411a81ef03ee3a3c6f68e92847708dc75184c90bee42ac74780350476138c7538ea5089e1b64194cb3700d108ee07681391f4508de09c84e1046e0abc0768fa2846f08ec750844d09c2320c6408e95065210ec2a8856912863a2c6ff83d90f2245b411b8235064a0aec0a381c71d310ca611d8ea1089a17dc01583d307b60f8c74d8e9d098e42d44c78e931d4e1b7c678423b89c24ab423b855d1d3610ec8c58037004a3a7475282391d2a1b941bb423982724bf210fc3290ade02bc09c8e9504723a5c10f87891bfd087e057821f0f523a2a10fc7910fe20cac74c916d0182320c64081c7043e0c9419f8335028e15449bd421f81a202fc10f823b1a6e37d2195c0bf21ee3a3c09c8337047641240f38d2f1d2508e674a83290f2e204c2b780bf06b605b411c832506e20f3474c83491a210ca605f832921ee3a3a194c03501a201a2171c29b18ba02bc09c91db0f0a01b41718dff064a0542165c4e718ba230a11ece8b038e2c1a116c60b1d3d08ae46f8c5d1d2a17dc74f813900be1b740fcce0718ba3a541578e9105663a9c32082ad1d2646bc3f5885524e20ac474c81f902ff02bc09c815302a215442b483251d461dc48d485e906560dfc2cf817e83f317dc74f8e8b03f2182c6ff41f998ba3a541578e9105623a6419682b31d4e19041568e93235e45643c887eb214217dc74f80ad03f205042a8800300d610f422492731d35087e02c90490d9a3a4c747807f054600d48b5417fa1e63a320a4c1391ffa3a4c3cc878d0f2220c402c88df019e4bd415e82bb1d2a3a9c74c8c5d0db6133c66f82d3075e37420a2c0f108d902be3358e07029218fc0a2832502fe3a2c10f802904563a441968e99015e02b40e481c102763a8c74684e119c23a4c0f6822922b21e44036843d086615742b58ea4815f08ac748817f1d1605141968e99043e052431f80af045a0c9441f422d85620adc74a8e9318ba2bea115c0af02920514192817f1d16016c013864b244a46f41198ea71d4a3a5474982bb0db6317474c81c7047a42641d3878d23b102be61284c502920514192817f1d1600a400d8021004e04e46418c81015e37fc4108ea71bc619243218e91065a3a6415f80cf078241ec65840af845602bc05a84c50292) (q (ReplayFast.packedGroup 6 0x4409f80d10cd6381c02c813b001e21aa0bfc0051d1e19ac7038035027e034403484771be9001609f866b1c0e02bc0028df502fe1e4411f8e9b035a4484103807f01023a4c9bf8e9c840f19ac703813f02923a2c6fa823f1d3637fc06891a3255a3a8a0d6c13f029219ac70380051bea05fc3c8823f1d3601540d6883d01da3a540088dff01a208a4113863f02763a943f286e5075e115c8df8ea6835b19ac703823f1d3604fc05d80af03ce0e920bfc0110cd6381c0a48e8b000a04fc0688059015e320c6409159001e21ac09d81c1044e081c74681e71d2642346c98387035a09f43b4400f80fe01f40078e931d1a48f4113400582e23a540088159000a07dc3c8879b22b2211409f81491d1637d40e48ea303823a3406080bb0cd6381c0578c83190216c40bf821f1d36325c1dd421f80aa0f6c01681e703e608a42b3863f129505fe09f81491d1637d40e48ea30cd6381c221817e83ef04fc0a48e8b1bea072475180d10cd6381c779806d02ff3a6c22692ad1d4100160b88e9502923a2c09f80d1018219ac703805910d646948b589790f221e14002855100da08a421e863f087105660a48e8b027e03443358e0700fe01f40588e931d1a48f489c4011827e03443358e0700b205247458e99038e05fc8d28785230221ac3c880c103ee3a6c0ac8e91065a0f5c1e5863f0022465c2a8894a82b305643358e07043e00d4747822383de04fc05f8232843f05247458e99038e19ac7038059027e03440bf886b0f2208b46fa41f7827e19ac703823f1be905fe0ac81491d163a640bf8e91065a22b20bfc66902b33a6409f81591d2205fc10f8e9b1bea02bc03f8e9303ee020474e813f20a63a3c0068001064a052474581c701a203043358e07044637fc116879122da465c2a88cca845b19ac703813f01a211dc0344223828244dc949421f827e222c09f8df50cd6381c221821f0f36211443c421f8cd61f9a0bfc1491d16071c09f80d10cd6381c02c886b0f2206440b8817f08e23a520c8cdf5027d05fe0a48e8b038e19ac703813f01a20c9405d80af190632040b88e950efe3a5c19a833f02fe3a3c01a847710c105fe0f78c9e82e303b409f415982923a2c74c81c7027e03443358e0723ee0c940a48e8b1d32071c09f80d1018219ac7038dff1bea05640b88ccb1d3505c601b823f088621843c8800f22b2089a0acc66b1c0e04fc0a48e8b1bfe088c1a78e9901a202bc09c85510e7a05c46cf83591d1a18fc17a82ed032a43cc2e3855d22ee164c1be4149827e03b41b885611d4219ac70386b906e215a475185610cd6381c74a81491d220b8c420815911aa3a7a0acc0ef027d05263358e07027202bc0a8834506e21cf409f80c1190632042b0856518aa3a841a38435087a087c752413f815e04e4116813f09c23a8c0e48e8b02a608b409f84e11d46072415a8e8a827f08b43358e0702fe3a2c0e48ea3027e18046ff413f82923a44116817f1d16071c74c81391b9a3a4c0c881590f224564103813f122505fe0c8837082b306440ac8e9f0cd6381c0bf8c5d047e01b474d843d051f0f6c2194191851e3a6411681910cd6381c09c82b51d1607040e48e8d1d460214547834a856b056474f819102923a440bf866b1c0e1584750844d05c6210443c428f845a071c0e5846c845b056474f819102fe0524748829b0cd6381c62e80af02720ad4749822d1d3600dc221823f10c21e44040800f22b23a7411384db064a3734194422d856a3a4c04381591d3e06440bf81491d220a6c3358e0718ba016409c83db045a46940408e9d09b637340678e9905723a9c147863f15820edc21e87ec851f05247488cf511b508b615a8e93010e056474f817f02720a3c11684351b9a033c2198e9905722b02116c28f0f0a056474f819102fe05247488c5d09c6136c7538e9d0dbe020415e84370c7e08b41c48e98857b19ac703805902fe31740c881491d220a6c26d8e9d0102494c8a580cd056a3a4c09c8551057a3a641e490eb064a0dfc1c682271d1a00443e68180857b05fc0a48e91053631743358e0700b2064426d8e9d01024b2443484e11d46138c75387710bcd0ad60ac8e9f032205fc0a48e91053619ac7038c5d00b204e403f81ed15f642648d2863f0ff2219c8ed823f1d360f6c1478d69237e10d474e8ea7019a19bc36f8461048e1adc1d588ef1d310a3e3358e0702fe052474881591d3e476c11f8e9b087a115c171423f806e110c6314159832205fc0a48e91053619ac7038c5d00b204e426a81591d4a237c06782b91d2601fc11f91a515f6476c31f8cab0b6908fe0ac84d50272237c06782bf1d32072c0e18ea3169a3a320acc1591d4908b60c8817f02923a4414d8c5d015e04e41eb8325058d05660ac8e9d01023a9c26a819102fe0524748829b0cd6381c62e805902721b6c320828f1d3208b44978cdf07ae0eb43ff82d2845b0b3474c41599d4e06440bf81491d220a6c3358e0718ba08b474c8159231635a421e845b1d4a08f452f856903963a8a0acc1490272460c0bf82c31d4e08b41608e9903223a4414d866b1c0e3174057863f047e10f422d842d047a056427b873b108633b4857423f829205fc753822d1d320644748829b0cd6381c62e87ed0aa2367c74585610ad23a8475181cb1d4a114452f422d89aa0644335834c832305fc0a48e910536) (ReplayFast.packedGroup 6 0x25e44d6836f135125e647a836d06d227124b7cd010ddd258e3b0875b068e0d624a3c11712a523e64a389b7022a23e24a3c1170222251a4a4cc8d0ad90a9e15382a31f410cce19983c29273443c18345df98fe27b22dec70f0e0e1c5438d8db48aab177c2de451b8a3617642aa47c581de1f121a6c659069924ce39193b682fb132c0be418b804e062a0c2c62703090236313808c86bf16541af492f892a1d0a410c44f10411fe638187f885c704ac171492984ea4d6213dc27b21b11b3e32586ce827f0e7c09f47ada23e1eb2491c751238d24660699208922700c498c48fd89be3e7a477c15f204d170e2e18d02875f06cc1d74187834e061a474c68d1651236e345932a91af14749a541d583aa444a46ac0e52719234e39e8f0691a30e745fd48cd85f22a5a461c69717e922e6265938e8317006c0c548b38eaa2eaa456c725156922963a98b9e8de31a2c37844a38eaa2d021c2c3850945198617b93348cb7198432d48a1a4462d9a44fc7ed24e612fa445c6810d0e138c958487b81c2331243cc0e12491215626d8d690fda156c1a38b989087014486d483f8382499a418c26924f508ee269823a904300d4631481b83ae3732409c5b3212d201615c867d19cd200e0e5877122451ffe2e485970c191fe638587190e220e1a3fbc127024222123f7c3db22c919062c6864086630d8c1d383308fcf45fc38690e08fcb174495347e39296119a3e9c3a327590806117820086630bac19847cf8fda12323e6c69d13b91f1626c80b28ab343242ac47a98e56432a3c4d2ef0a2618323bfc1170a751ab608b81a28d5330bc0ba89de8d4b1a9461d86ad18811a9635286a918711a8e61f8c470d463112241c5c50d32120c20284c08e6317d40a846dd873a171c0c68ec88d9b186c30f82628d7714342ce46b9873e08444b446b78d0e1a04358c2b90da50e16358857707091ac6358857b0b022eea358c9610ae6258a353c9190de91a862e785468cf3014c71b45ab8b5624a4755466b8c264cda334c0530a8642e4099466586a60d5415d840c8cbf0dcc5b1464982ea0e9c86f8cef070519162cb90768653183c19446418a3a346c2a38053119d18f61768b0a8c571a3c8d645f7807a0fdc8e880928bd313944c3834315dd179e0888115137d177e0ca819b03b216da2dace6f092e39b227bceaf1ea111de23b84f7149916c61d087308b57022c4948f2d04da3cea2c9cc55086515ae00e8027025d159e05f8b208a1f009c0158db71a16108227bd09f08ee0fbc51d411f824a047c442447b862e37a223bca35213d11c607080a888db045c9054461874e0ecc5ba43fb8c5201ac8f483fa87b3134c24443cb81ee1eda1e2c4cd1bd50eee028804d03790ede07e8196830f03f40c343af81c20e9602580a4871b0bcc0aa438986e643721c3cc55086d0dde39289c3165a1c721b8c89116090d3e1a786510cb228ea1a7ca3d0cbe29a21a6c65514d90d2e34791f48693009c00d821a868b1a5482a42c3824a0b0a1a1c7511ad90d063608af4867f0e7c4e18320865718e431e87190eca0c82194c3f50c550b8e38d8717042a106419087650c750b4e0928320859f0bb43098b0b1fad0b363f9912e85970e7c69c42c7898612fc1ee92f88587083c00142bda42a0e3a15ac2b5139a044456a42b5822604544d5423d89a612945aa423791fa24ca116c08909ba41aa006c00d1d8e3af41338ec0844f089c7728f4302ce38a2113c2271c3e0584782422782ba056c72d422585ea302209ccd770272089477081691c4908960b1815f1c31088e386871b06a5087e39091e4840f1a5c34e851283ef1e743c887ff07a24c6427582ce835b045c8eb853a833b1c9472a419188124c2a0bfc69b0c7505c61d08cf682b31ee408d414981f225ba0a0c69104a61a1a09fc20f02560c8209dc69d124504e65c2816502da385a05ac4c9039621aa059c2bf22cd02c6254933c815f03f48214011927221f41d683b31289003e0228b5c800f132406b84970b4205ec3e987cf033a1e8c23a8007012500360068fbd04d63e2a006c26d04d23e1a002c4810d1e3292000c13f01da3a54000829d1d320a64749829f1d4e0a6c74880b302923a2c09f80d1018202ec3358e07015e320c640864b20a20cdc1a083491d2e4dec0b085511932349c3c84001829204fc068866b1c0e00040068df5198e132426580051d463a9c748855d047a234c74c400d80020c940068e910322132475180b502923a2c09f80d10cd6381c66391390aba37fa006c13f1bea00163358e070992132c7518ea70c9608da000c0051d2200440a48e8b027e02fc3358e07027200040b08e97066e45a41e0837500070bbc8744001800200440028e9100060d0409f8df502923a2c0e48ea303823a343358e071906320411b85b1068d000e09f800103ee1e443f881491d1607047468011000a3a440b88e95017e04e46708e93000643f4747400383d634ba000c011000a3a4400081491d1604fc068866b1c0e01648b58003006a20147478325044500060a48e8b027e034405f866b1c0e04e403f807d016200040068e931d1a01941c6879122da29940a040058cd6381c09c80051d1e07a409f80d1017e00440bf879122b2089c192800f0fe205c474a8d2f1d2608a40a48e8b02b2338411281c11d19003e0028e8f03d205fc3c89159044e)))) (q (q (ReplayFast.packedGroup 6 0xe8c1cf839b04ca1754196895717060da62c08df717350cb6476832d0a0a271a196c32d06d20dbe4a285811bee41e21b4c51902ea169442f87db1bee1dcc47f90de865b14644ae89af16862b342c08175176616948ab8d6710b50ad64e2857d13790a8e0ba851926da4842143c175079d09fe85e88dc846f1dec4784017818a264c00b41f7a0f21dcc5a141bf8eee1aa20c0c07d0b42133459140178e7a44fc471401182de0e8c1cf839b0ece1d843ad826506de004446b9127025a4ce4013802101f603fc07e81bf1e52060402d85a711ae14743068f790be617c42b3915f19b20f1c83a80d101ce3adc7b68f671c660a740e38031002e3ddc8db849315ee49e47c08c61086906fe1d18265073e05bc1b78011224e159c3b383a911ae04b407d81810c1a17c42f98cd907360f1c13f8027267200848af80e720ea01f407f85a70a3a1d9435381bf046e07dc66091b715ee10d41cd875b12661b349bc41bf81a215443ad876508d206fc6d88af90da619ec49941bf88d209fc03e81bf1dae3ad470a8edd1d8a3b445a8805b089e41c20dfc1bf016e3284143849707a21e9c42284ed09e2113c3559046850f403c14e8fe483ef3f8c73d90392062016445c41bf84fe07dc26381be84ff070c0e08f4a837f3d6c73f903d0382133c0df42378ec21d6c63086d283ef01f40df8e7f1c563944742849700b61b943c741bf80fa016401891a5002e46047ad900f1fca469c1d6910c8303180c2ef4011802215a41cd83a3002217cc0c0912f03c906061cd816f074600442f981990be20e7c09883a906d20dbc2a882650c06079406880e701c203b487a81bf1dda3b9c77e8f1d1c4200040c0829d00623bdc19691a722da07da0dfc1bf075608dc0888946846f2b144968de1158506fe1e688f9125506063b0875b1dda3b9c77e8f1d1c4200040e1805b053a00c400b8f1b030249e41e88f250f4246044a183e30c990606249849b236e3c5200bc497076900461cf83a302620ea41b4836f02de15441cd87670ec21d6c4ee860d1076159c06581cf03a20604151807d00223d2c87a805b01f220fc7ce827f050e2354850900b1f8e3e6480281eb002d00463ad876107360dbc1d489dd0ece18341d185671076032c0e781d1073e05bc1b481810546421c84d81310eca0044192873d06b22fe40df82b5208a3c840d08edb1f3a09fc81a86811f9e19bc11b42b582de15441d187711e4a3d840d080f510a63b7c3df8f9d04fe452c81c8fd3070246aa151d08721363df47b6877100223e0439e835917f206fe32584350a1a1b4a0c0c13103023bb408881130ce906063b3883b039e07440df860d026215443b2818102ea0ad4786876f1e4106061e68f0d1dce0a8c07c8b3b03020eb461943cd8222044c55d42a39e423b9c3b885a11e4a3c6c7a2906f215e12147ce8efb0a024ec4151863f0c9635cc77b43a986d20dbc0b7855107460e7c1cd87670eb60ea41e689dd0c1a20ec0df81cf03a2426c84385a90222177c098896d1dda3c347738f210b460e9c0ba91a72442178a2d4c98d129a05d47b6887d1a5246341ad85a912f9169e28e8d84876b131c1da43cd86d205bc1cd839f07460dbc1d485f303ca039c07080ed079a2d0c2d1c77b1bee2da21e7c1a30fae1f5440488590df60c0a1e6c5f30ace0f1c0cc83cd173a25740ba811112da38cc0d18eed11ae1f5c85688091e52058490843cd879a04c44bc90f5079e3bf21e6c3cd1eda05d43bd8df7185d0f36893810f079a44742d143cd85d205d486f8f670fae0f3496f43a986d20dbc0b7855107460e7c1cd89350baa17cc2f88199159a2b7c4608937157e22fc6f0817515b2235c89385670c060794096810f215a41d41e38f7901a203cc32490df1e523d9c7b687d5053a0ea442c91dd098e169a49ac36906de05bc1d1839f07361d9c3ad89dd1076073c0e8909b210e2b3456f8937157e37840ba8ad91eda46344d5436987460e7c1b492dc90774bbc0f24369873605bc1d1839f06d214163b987771bee27121b4c50513b226ec4e383690b52274c88e883a8bbf14748348d848b5326bc2ef436f8b521ddc2d485890b2205bc1cf839b06de24d44a4877b132e2da46f08c2e929325243bd897a92930da4088877b16a637945ff4935a2f624d43bd8abc926b1dec56e8de112690dbe2d4859107460e7c1b7877b13590dbe1cf859107460dbc2d4858902de0e6c4a4877b13a125264a4877b13ad25264a4877b137125262ef88fb8ef623fa2efd1d721ad16a62c4858f0b2205bc1d1839f0736177c2d489c106de26fc4da89a911f62dac4de45a98b224c3c2c485910b5216442d181170b22435c427880f168622bc90845df87460e7c132883b0b524c3c2d18773022e146483c90d702ea211c42c88150b4a1dbc907416f87460e7c1cd8265129227b42f589cd13ba20ec2c787fd0bbe27b40b785eb0b524c3c08b8a1516864844356c80d0fb21ab250ad30f0b523d342b787670ee641e45b981ad07da0fcc8bb9227174127761d1876725de2ba24e6c949073e1ff43bd839b0bbe27b40b783a312920e7c47f930f10761ddc5b492bf242123fe47f8a530226044456b48ff92f623fc08b8934936f14347a645df8bbe449a4d5cab9157d25e6088891092df1d944b7494987460e6c39a852513da17ac2c8894891eb1c64332436f91ea) (q (ReplayFast.packedGroup 6 0x2363aa808c8ae715cc4bf8bf293bb43044aa492587fe24924ecc5c10ed124e6015801f0435196e32d89390cb628ea4e9c68b0d7a1bb20a5c73b06a20d4c118814b231d2736391871d0eb2152228fc7230ea6147c38e47ad8fa21eb24e3c723209625ca366c2b70d9927163b286ee93830ef41df80ce937f05dc4dec011052526ee3ae86f493731c5c30e854912eb04ac4ba494d851a253414849b781364aaa4dac7630c0a1bb242ec69510b9169e46b85a6935f4d142a449ab8ec61bba2d3c41f0b4d265e26a8592931b1dcc61e497992da19745d84975824600b22b9c57b0ae625d24b7c7170c9d25b63bc9246919b233458645278a4e49d24b1c5192716484243fc6c910fd257634a92ea92af16242d349538b0225aa3bdc5eb07691b263b9877b16e911862e5819c874f1b1c36480ce821f043c57f810f08c22cd2087c10f074e2aa4588494d809a08724a4c0552095251e28e9274928b0c3464f48bb873e153445d85230a42083c105802c9287478c64f4941839e055a2dac5b52402125424d8e10927b304c0de428b85c20a2a40bc3a3128115ae2b58320876f065c1db8349000502362e6839d240a0d0c046462b86c628120cec69d033906163e6862b030914d639283a106850e0e19c912486db31cc2dd436186da0d8449e417582ea14d440b838292831a7405082929273194c51e4935a05a40742d08f7490e32ef44388bca925f0e74699492b8e021c72488c69520f924060e681a703c91a860418d13005a412c201c4030d4123ee1d781b3025a04c408090e491f304944f1423981da08e2424c22f109123c607d815291db2a540a945b58b6a383a475c2110d3627da45dc8bb0641239e09481710e364d0a471c12902e21c6c2a448dd8aea42ea460d2ed0b2e1c3494848bfa2b21e447cb48bb8e36153245cc3a301421a7414a48af9096194430790fe915704a41d093430e360c7243ec6970339217e2e492a890b717243064859948629bc32a8a7490a743343858638902b021496848098ebe18323ebc0bb00e51f563ea8b01251629b23eaca7d0cc6290a3c7c4db26ca1fb23bfc421083a1a648fd45af8efe045c49c42258b66089215ec5af09ba2c3a112c225057a43ca1e3c0c31a7a0f1a3a2c66f125d0256263849709da48bc04a46fb8b2a1ab62e4854e86cf45c43ab83668d57412c2a646a997f2334a27bceaf09ee3ac424d8f588d4b0e7c18e46a394fa27cc1648a308cf713942fc42df81da0b7a33ac5c10a4a1cd42f5864d865a15b2324c1d30c19190e2a1813082bb190c72b815d1c35190e0ad81611e01059e7718f4102ce389a2f8c069122600cc00043978736094c46442bd857a0e5a28ac5730a2917b626f8f8e8bc7021c95945df80fa22ea2d4c553107d169639188e68b472b9c843450580b6017479c44bda5e227fa1dac5250ad90ea67788000871730fc6238651186d0de61e1934f1af50dbe2e085ed0b750d762b091c886071a9435142e58e1e1c6432742c7897e496c25c42a38eca3f5c14086f4850f137c8db427f8caa183c97941f78a4604b20dfc7670eca0b1a0b7c1d90331043e5548b468133006494f401187460e7c0fb809900221dec0879127261e1ddc607811713bd004600881f704fe0e9c175809902de0e8c1cf8287174a0d741818807102a06fc1c142878ef607da008c1f7002202643bb877b16650266008839f013108de2f9879480230dbc1c582a3050e143428380110ade200439e81f707460e7c172851d11ae449c2d39245046e0d92172c0110ade0a8c400816f073e09fc0fb83a3115e1dec3548c0f13be0ea45754287802215bc1c582a3100209fc0b783a3073e0e6c3b387650c1a17542f984cf05ca0dbc1da873d0a3a235c893810f215a10bc4b18993115623ac14388c085cb20043fe42a3897a0dbc3b380110ade0e7c1d1814d05ca449c0a7883b04fe05bc1bc8df705450de61cf83a3029a0b948938378897b0e2c39e80110ade12f42f98767074600442b7838b0eca20ec0f2860301761a9a267c3c7056233f21bccdf706f112f63b3860d0ada14342938c22879f1d9c26a90ec876b0de4151c5d5115e0a8c48089d30b02277a151c3b5131a25f41518936876b0f3c2c08c2f076a2baa1e7cad9050e30021e6c9af1222274c0888ad886f307dc1d1839f11f509fe6fb827e86df1ddc0fb42e58262235c09642b5829a043213fc39b188607de0fb827f06f21d6c3b0839f07460ad46fb912711ae0dbc4a041f78eb60e6c15a837904fe0b943b0839f074605bc6fb9127021e235c1328303100e20540fb83cf138a0f345cd43cf860620343ec8773138e437c5ce42e585ca0b9c174918d15d90f365d98175241e1d141b7c955025909fe6fb827f06de0ad46fb83cd1e990dbe15a8df71e9a09fc008856f0e16449c46b851d06dd0f3689388d707460e7c856870b002215bc2d3851d0eca15b42f985f120ce340437a4379873e37dc9638aca86df221407d856d0be617c4321896e86cb1d843ad8fd70c26101c3948842856b37dc15a432d839e20ea15ac2b5002215bc19687670c1a2e241b2836996da160c4a943658a1a303215ac0110ade0cb43b3860d02de0e8c1cf839b04ca0da409889dd1076073c0e8909b06de37dc4db82b502ea12f49e9836506f23baa1dac17507531ab472e436986d2255a196c01102de) (ReplayFast.packedGroup 6 0x1d4449549e387be22aa461c08311860a2e04380830176031414549858046009431249818e4a281a4b3ccd90a111a166b491bf0d0914561778399214e14541db48ab83e6316a141c04d0505148e4b388ab0a46260418689e28a07261428183208ad7096c7b7856a938704fc1cf831b0416270a5cfc50107b12e760958946910b22147c244fb9e9a13ec37945098a1242223f1c4e10fc52e0e15f8b8290e3194c4384b9b87b21bb25c4c3a91ddd2e16025812e97074c0c60e85b896eb139435b4b738a1a16542e48b1c96db35a42e18ae71db236625b5c409211d233e2e48d85135e233a5b4c0c904ba14525b0cc951af6076c1c845b599ce0f261c78515079113de23285b502b613da28ac38f03ae429a23ec51508f92d762a18b3896a735a4470868096a339a48038443202116ae2d5815b1c112d363928c9f063d2ce65878998963b19240f2489190de10e23b5c60b02c9059e224844f200505760ae81668da703343b543b3817e03043694371963a0dc41d98891167121d63b9887495734ea414646538ca6300c1f783f317cd194e1f883f317b90e2e2e092ba82db194c1c5416582da059455c4b498a021a3c83e49d9a00a399c224901492b70d147a646af8ea21aba32ec75313b105b67a58e6702c23fb20b2c16502da389a32bd3a112b5194e32986570cba30c25a3c4e309b61a22597c485165d2d16323852695f302ac8c28320824b0494105820f14f1169e2c4895707b6169a521c2ed0e4a290c57d8af885430aa41508fd495773c8c55d8e84952b2a545c04b11a06e2c447e84b438a863aea5a0d12708352cee2d08e7c954728644f5caa313d61144222844b1cdd2cde30a868d11152cd6642819896032c047164b338ea2186c293cbc90a4e00b2232c39508ca3c42598c7510c3624ca594ce3d1ca6099c7254aa393d62a8c223843f1d052a8e73a844d2045249e00684511c110e4e1c98aa30afe249a4a4c02908410266594841b0132285c09488e31292152231cc6390656186430b88f893d727ac598844108863a12598ce7f089240ea594c5d10ba6106a580cf5d08863d5a57fc71b0a4225d41904aed95fe2bb24e1c9c3160127be4f78faf02c63cd24f7c16d02c23cda4f5d029203e113c73847418e82240a4ccc05308411d064f589ef13321d044f34b2385420aa4726426b9f063afc1358fa096431c948364b118cde411a587c029003e04ba586cc55213a164a585ca410eea291257fcbd115fd2c1e7238e770cde39b2191c05300aa0c8a577caef160e113c2208e58960f39842218ff2960b305c61085d9186d2c064ba831c8e83044c1f9874122f92bfe5e78bd695f70c6c18e805120fd2be6323835495eb2bcc1aa4aef9ff6396c2248ff095db2eb45ea4aeb8a1a192494a4ae99a0e264c8c64ae58b92361428690d50c9243c256fcdbb110a25ca115c4c904552b668c584b89597021c041829291a31d4c8ef437991a20de4016433f84160cfa526ca4d20ba2b2a45cd2051e99205e3098932847322e411c8816915722ac9a684070b012b56149930705290de60c481d106f12b4687e91bd254904ee8f88b770275179e2f3890a959b159c66c4aab849e473a42cc15502ae04140c1472b81a62aaa0c7c021031d142e309850a830b174c0c2465b8cb6216233ac5910ce9146e395851a9063034c418450f8046143a49fc43d127d2b2e5268d0a92cf259c4c0d34d1301148e9a685229093187c42449118a0e2442497c5c7125d238e2e888e285bf0ac416f418b8052062a526c617149905ce3ad8757052a05cc149485587c62152562c05922d52b0e3aa907a91a700a446943fb806a0fea115c0db04552b0604193aa955700f45a4450f803a143a1e5c1690795001e0e28006927f113c49f44b781c212da3dbc1690f6d253e9aa935c8b032aac092457d825248c21b4c3690b0215f44a74967a69a259a55fc7ed00e12616029842292fb1c741ef85411c751b262be858312f915de36485830aee261255ec7250a3a449c46b812324e92aee0ad8f5e878f03141e34a958ea643bc292927494db1c9469e933e931b174454a49818252239c9a1821514d90a0e1418d888a2b14545fb85811301194e4c6865318692ae67a081631cad2ad62c58d2495670a6c88a4aa98812130a172c71b0e1e46cc17248eb873e23aa0c7c39b0052006c9ae93570496063c0674a9788ae15b254ac1292729064e0c99386824b0e846278323024a270a543c8f9064129e61d088f913860c72401c4d1100515ae178856a94eb02ac3e44a6d841a412a291c5d102522f9447185490a464172361c6c30de5169634e85a4928f1c8c4a34a6981fa35ea532c053025d298e3bb8bc48aab17042aa45af85d216ba52fc8850c9d278e390863113c5294e1d1821e949b10149d74a438e5204ba51ec61307b646424c4c5291429133e20993ae8547032405e82dc850b1a4c390885d12ba172c28382a3050a137c6c6929d05020d0a142c5072112262414283448547141c42e8721244e3f5c36182a3080a0d142678b2c8f5b1eb4038498f8e421d4430a89548d0742d44c7868294771cec36282310c9d28d652b86ec942b1cf467549e38a7a1c724efc1d725c118f639e851d1399168e82e86170c79142e30b85a289f7142c27d80ce92ff0df41aa44cf8d261d543ac92fb099e109425f82832555))) (q (ReplayFast.packedGroup 6 0x83204cc12b06f608cc705800b013a0264001810e8133382c399830d0306015404c821b048207d41b84183a6861c5c23f410f874205c447388e322c20bc41ed92ad005a1fb42e1804f090d0276095837b0466382c00582e5061a02743998ad106e2186c30f861d07421c941bc82c3061616d204ec3c30e4a0dec005873305ca0c3476180ab025608cc866847f0e2e182c087809d0aaa059a087c1550306055a04ec733219a182c38b8725021e11843f6809d140d043e08783c3069d0b9611983a102560dec00587330e4a0c8438d871906660f6c8c882e508650cce0bf8233001604ac00192c507420c8428783330aaa182c0b3cb5102ce39942208e628aab264454d450f90020dea23fc30d0e661c941b890fb061703342c9423384660c34287423384660dec09588c085cb03348d94233a49a16f430b812b0a1e16f4005837b06160cac39982f300061c6c3f6855502aa0bc438c856f0e4a21bc2b3860b0c0e10cc1728769003e08cc36886910d5e14cc23b93210c7108ce39285670466000c89883450686306443e847108fe11dc31cc4f7148e29245288a4b0bb21ea2287c37b00161ccc392886f0b250cae399832b147a143c11980cd1995185e4378cca86df265c4f5430f94661df453f412b86f6002c187831502561ccc30b82bb02521c9431c871d07ca422c3f6859318fe0dba31cc7250e2e047c06291b28c2f0dc446f811e86e31c9438e83e523210aee8de83c905764a92095c8df062a0c5c187837b00161ccc2de837122c204ac4424371961e21bc21940f185b64b5c07883708b7b0dec400800a8b6f033488c400b80161c543ad8af90eaa0f0c58180708017237c005447f92062424483890f122a3cf448d400b8016224439292050872419498a8bd285af1a5c0bb807705ae0a521a7c90d140a28e423b813d1e9105fe5108777148902661868725041602643a38e39128502663928e390131002e5b8889102fe0dec392800b01560c341a78b0a84cf2aec0af81691c59002e1d0837b258a2c2c16585cd08fe000c19082f32542055428283332316366421c9065086e4c542db80cd0182007c5808c13127a41cc65c89230b7a002c133853286e30334103426786e2264409e8a10801740648068fc91f363f748088f7104ce002a23fcb0b258a0dec392830f069f214c23f434d80362522165c34d069e29ca0bfcb7102fd08361d08aad064105fe1bd8725041a05fc3a38639061a0e1a0bfc37b17ca23a410682cb0c2e4c5418680ab0d9605fc16d89eb15da02ac10a83a1033e05fc82b89410c760f0c0879013202e3c3c7ef90091cd63d3c06e80f50f6d18ee36e85b50b9a183406690d28c2f083430b863b0ec64c546cc860c841b0b2c1bd820d0e8e0cac1868725070d08361bd820d17cb353c8f6420d97ca02ac106847fa62a27aa106c8e90d960b2c0bf8be5042a08345f3830d06262bb423f85670b6911fe1e1847e97cf412c2a54be585960caa23fc10f08fe405a165c30f06f61c9416588538e8e0e1a165c31710a60dea0bfc2cb04221c640bf4bdf940604f451249458e4a25125edc439086e030496d4223819e11ac0e882229247173438f89230d5e029a5ebc01b05f22a725eac2f92189233638688cc97a3360c68b4bcf8fc21db2006c65b00192f2e875914f05212ece587843688cb04c452788ff08c9217e4c9802d0d524b0415a46b78e7a264c35b802c8bf31cf45d944818a02172c2ca885f0df6192424085f8856b0be415a45b79b32462c21b83e50b6d1fe63fc8b710c6917762e985dc882f101420b8992978b2ddc25f4ba391ae24aa451c8a317452ede4518bb717452e760918b9c977f045c52c492d8eee24b25ddc775145f29fc3bb8a2e8eeb1dd43be8a3293f74c6c8f3486d946621b449049f193e208144fd45218e360bdc17c89af0a9214840964bb78e6e4b8a1d4c2ed189d000600083a904da3be25d9c2f919c9049e093840f2685120634780c1090213e416348cd8e2e1c6c466489fa52e2b9204ec09d097513063f6889f09812ec65f883f5181d27a64f48bde975b473c2a34bab83fa2ae25bac2ed18a634624b9c3a70c9d253e3a88972856b14a415a4925810e020c1484521924a416a0fbd0e503ee06421cbcb750d01094e12983970a4242044a74ba590862df601592f68f171c5c3c54b378b2a35f2597c09f08411bc637890ce8df71404204885f228e1bec5be91050975254e2ca895284c7098c56a48a38ee6228a572c3f50a7125ce30d897295832a3459b433f803a0cfa4c4c02913112a1e8a88a868403187c10045218c422cba201c52108050c9e3a98751215e0c9a0a5c2f902950d961b29226876f0edc0cc46a180961a820c0c1c50301200e15588029373187c4dc4a878562321a47dc04b11f50fee22483fa942b038c56049e987ea0fc45df49539aea2b9247ac29f13d11ade0a68664812b035c04a42638096098a30cc0cd21cd1396117835888331c5c38888f4880f10642038ae8890f174400d81271279080617b820086db147468d89af26722854096434b822e4e2c88b40e981d20a520a0c487069617140a086b709ca032c1b644d9a74e440a1d9c48706961adc1d984d9058d098e55c83a5017e098a30bc3a10e32185c30c8a868d931b244a98bbe9147228c5194ba18b8216e2552c3f5154922860e488a09257) (q (ReplayFast.packedGroup 6 0x454c3369259057a129c05d80c1017e41d47d280e71c7e0b9c13f8fa1053209a41c0824506ae1fd2185c0bd0176014c07d830a87030dfc1c08b831f4d0fa626584d686d721947d543618c02037a068c2e701de3eb40688fb312261b946ef427f8926126c2f683dd1f51038e36c8fb281c31b947d940df81de3eb47d884c906c203847d583e304fe3afc06f80e31c7e3e9414f829906d63ed47d088410bda476c254823f1f5109fe7d8827f01de3eb426483e905ce0dac4208357a3b6244a070c0ef1f5a13241ab884123b603821f4c0ed1f49038617380e11d7e244c13f435785ce03bc7d680d109da125c75f80e306ae3e921b0c361072b038475f436b85ce03bc1ab8fac86c303bc7d68fb109920b9c06880c100f60d8479a805b039221ac964883d10d213b4249849b092e3ea47d5906f0b3e17842a8855319963eba1b0c0ef1f5a3ec426482e701a2030405f80bb01ce1f0c71f8fa5006201a43cd884506af312c7d9430788963eca173c0ef1f5a3ecc227827f81ce38fa11cc4491f6508562288fb2842730ac799826504d23e0c4028fa0834b337466d876882f31ccc39c859c821b21bc2b3881508d6043209dc15b09b104e622691c2822f264c1ab40b18e223d8c08b92c10ea61d443aa869b26d2133c31a820304220fb42058139237202c4258888f084a1f043ee876d0dca1be422587e9255a22345fe8b5b13aa16bc56d41398eb604e403993c1017e11cc14841398ea61d4485787ac822f174c1d187210d5e02842e983a30d361c841428139022e00ac014801f080a120c09d861120da182c1f48755238a24f208bc0a107461a6c390811709f241b48aa8b2c8273084411c411781421a6c8a48117019a1c841d182850b6e457423985dc822f0e8c34d872111a23302047c13902fe05e4047860d0b9a1d9c3b1885b260a20240d28117056603b4867846709c60f6c4498815150e0dec94d82ed0a061044108929d167e2ae20d2c60d0ec61bd40bc808f0c1a1d9c42d930501da119c59283db064623ac2114179a25618343b3808f258a484c190870f25d225a209cc85b260a10f40bc92c5027105e621e8179011e10f442d9305015608545514139887a106c4f5411798da1832047c8870a46119410181390c1a17042e6885b260a023c3138871034a084c4e58be317ba146408b8539109e203c1b583088427069442d93050272023c313887108ca080c30685cd11fe084c13f8ae50dee2204317427f977a09fc43b880f06120c1c5db82e7163509fe769827f180e1af460242139096213c439880f1ac506960478465040604e430685c110b64c1456e8ad315ae2b3c1b0851915ca227c4258ac710e61af413f8ae2811f119409c860d0b82173442d9305034a2b844d68add15a62b5c567851907de0d84047821315050d8642d860d0b9a23fa0d2c85b08ca080c09c860d0b82173498284a111fe216c52c930510b6183409c853b08ca080c2e68535177227240988361061220343ec81a501160b941ca4535a60a216c30685c1027214ec2bb846507de14d442790d70afe25c22bbcbff17c60fbc5e3453b88ca04e430685c10b9a216c2bb8bff13ae2f1c08b8535109e14ec2bf898a8aef216c232860d0b9a23fc29a884f183e2962109c21301562a8a29ac203101e0c241838bb705ce283a250c87113b630846018519022e14e4427880f06120c1c5db82e7164d1196982885b0c1a173409c84650a461ff41be84a08a4725648664465827205e67eb88e11f7d04e63068763139e18342e0930510b6173409c906f09c6221c0768467193601bc00f889308c904e6271860d0ec6273c982860d0b820a1c2e6885b0262221c40482b307b611644498179039e0df409c891e8a1f16cc86143c587aa12641e29391012513962a18c0a800316ac0008b8880ff01fc58b44d78db213ba250c1310836221c43888ff1e05121e474927e86c32edc1b0936088ff1cdc97643b386e602621d5ca6316dd0de6399938501321d2a1b8c71b0e1a13921a7c0190fad0d0692c90610c190cce2bb89570d910cae07a9232861b0dd439b837c8617054c5da815085cb1a4c17286ed2326137c8f691b7084a18dc98b86930e42197417dc281219d0b9634984d3179a185447482e5236e143428893bd278649f40e6918285e31c740f9810920a50b96044861505ca4f0c26b42e589a623a42f791b6858728c450e83ab1501098614d921a84831d54330822f1555002e120927f008e015400f800b03e2143495e846713a61a2c2c78a3484831c84130400b801607c42e682410eaa0e748a6927f003e01540238051009a0eec497891103c607846c982c319ce4d1c95e82b90c06182c377875d0d5a24442e6839d0eaa453417288870b9a0e743aa914d186e303c316808c85cb21d43b98871174e0b942288e731cc61dc473b42e5a05a401c3b8902e8587021c345834305860d0467942c38d1619f45cd400b8e3e002c130c693155e0902005c00b043109060f8825b209a0984360868b0ddd002e00581f10b9a14d495e400ba4fe01441d083890b9a14d4305826110022e1c6fb800a828317143478141076508ce1028b1e832316540c8420d8a022aa20c1c12b163249ba095c4c7092a2262087c4a105f5027606480bd05c1026604c875507862afa04cc37b00161ccc09582330132148c309847f0656) (ReplayFast.packedGroup 6 0xf671f8fad1f66070401880d3000e113c0db89190926125c3c8879b1f5602e442292630b3e46dc14384c50e9a3ed2007c00f01a6484c71f400f817a00f47d7800f033e001c71f8b4b029500f60cf80bd01f23cd40d3803b007a001c22381b70e56124c7d58f3113da41ba07cc1490aa2154c7d881a71eca03e40e084e1007a067c13b80930f3a02e40bd859f21a509de24d86031f59052601e819f000e09dc3d18093092612647d5906f0b3e069c7b281c1029109de00390a1107e069c7b2425f8c063ec20dbc91901a62cf20c1ce3f000e01aa037ccb3107d0116022806e822f02f4249849b074a3afa087c7d51f6503462a88553086613847d8403ba30e38fa003c0bd022e38fc0c189ef039e3ebc0b48ef501f6487c4808f6501a23cc439e803b1d7e00c406980071f5a35446a986031f6227b40f2819f036a41b40db825f07520c4456483c70b463b0c7d483c51f56043c1f183d884bf354c0038fad0306045c71f89ef1f5e05a477a8f3101a202f40e780fb03ca06d46a8906d036e067c48089ed0c063ec47b2803b1d7e00c406992ff18163ea41e28fab021e0f620dbc6090c06255c28e84af09aa1e248a688ce81a3045c71f818313de3ebc0b48ef5243e03ec0e780071f5a02f427e80d1036e02140d389c1032906de0db8fa5022e38fc0c189ef039e001c7d684fd017a03446e68fa10532180c7d88faf02d23bd47988551243e00ec75f80d300b235446a98f6513da06047d588d3173d03460038fad0c063ec428081b71f4a045c71f818313de3ebc0b48ef51e62154490f80fb039e00ec75f80d300b23e9c39888bd053a03420dbc1171c7e060c4f781cf000e3eb405e8d510a0213f468f8a87000e3eb43018fb1022e38fc0c189ef1f5e05a477a8f310aa2487c07d81cf00763afc06980591f4e1cc445e82a701a303445d0906f1eca06047d54183800e052e3058fac822f02f403b800708ba3eb2082c131025a04042a3403b800e3eb40bb8e3f0c163ebc4f7816924d23bd2003c00702ee001c0828ef524d2001c0828ef5220a09940d98e3f00763ea401b80db00b202f479a89ef0c023ec47d984c9039207940e681d11eca3e9c03e81171f4a0a749cd411784ea0a9c4f041059c7e00ec7d4844301b6056c0b48f351f5e15848e48b9100523d947d9810516b2462c52b8fb11f563ed42d0849524de2c641f441059c7e056c79a81cf02d23ebc2b0815700763ea408291c9022e3ecc4438d511aa62334003808309ce02f4215814b18c242047da86f30db2360c53e411797223d943f68af11f5613847d885a1030500ee00380bd1aa2354c1ed803b1dea056c0b48f351f5e073c2b08457255a055c5c888cd0fda4a3c7d88f650b7e3eac2d08fb3110e113c3a58bc680770f6c0d9910503ca073c4f784570a8626644758130800f35446a9803b1f52045c79a80070186032c0e881b71c7e27bc0ad8ef500a6150c1ed84571996266485284350ab6184c1bb872909c906de01d8fa902a302f45a74007822e3cd401d8fa9000e3ebc4f7815f1c7e3bd406fc4592309001e01d8fa901be045c79a805b1d7e035c05e8d511aa6118c71f815b1dea014c5438fa703ca24040cf81b5036e18047b287691f6203e42648007106e3eac7d083dd0cee0ab413b935704bd045e08b8f311dea3afc5c88f650342073c0a980f300763ea40a8845708b20a8c7d7415195161fb47d880071f55045e0e7803b1f5202f408b81512276006c77a85611f5e05a4112c8231c7d045e06f8d51150e237c01d8fa9044a3bd42fc81cf0e620f6c08281171f5e0124151c1691c7d08ae15984df08d5089601d8fa901be354446f83db00a62a1c08b417d98522e92070c44f1f65037e7d280e11f6602f401d8fa9169e38fc7d28ebf01be113c489879b108a05f43008d231f6105f683b887e81bf00ec7d48ebf1c7e00c422b8e3f1f5e27bc0b4822b1dea3ec406f8f30816b035c5358092807702f401d843d088601dc71f403b9d7e35446a9803b02fa02d406180c524b902d613f8e3f093602d41328c790f4e211444c40b59aa22a1c7d3827f1c7e016424d80d700f602f4984819f150a1e743d38825108a13bc36b82dd05460a5c15682b310d602d47d08fb5038e070c7d887451e6a3d947d58103044a32520bec03b1c7e3e9475f8357008f126c3d0883510820f44799817d04ca09a47c18fb51f4207c440282b904ba3eac336874280773afc24d803d00de006402380451f063bd47d98629026e0c2c7d28f3300761e8400a83f88617126c01e827f061620a422f83fd0a623eba185c49b01ae493a173d1c91e6909fe26584c91f6a36747d8406f817a01ba0d7c49b0bed04de05e8076815f021409b81af015e270464883a4848b490c63c4105820a0d72068cfaf01a227ba06fc55d0ad227ba068c169192a3bd417a8c7e817b0e5412280bb0182037c05f90751f4a039c71f83611f5e0b9c0778fad017a2464615879b04ca09b413488451f063e844538ce71f6a19f406884c71f5502f606f80e71c7e0d847d780bd13de05a477a856911e1091605d80c101be02fc83a8fa501ce38fc01883611f5e03bc7d68493092e126c7d58fa907ba454c92c82451f6a132c36f8bc101ce38fc1b08faf017635444f781691dea014c18580fb0e01091624980df01de3eb424b8fab09363ea41ee850f1eca))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc1ed80bd007a2d3c71f403d8112003c77a8039000e24640db849320de143c2cf803d1ec9038e7d680e301f203fe06b800f1dea00e4003845f0aba15847d88f3501be03d43df91cb225a2a14049811b1f52124c2978049143103e607186d71f5a035c0078ef50072117c3f68fab092e131c04987a7108a13c2071cfad001e3bd401c800701c338fc5a58fa901c206dc24b8fab012b025422b87ec81c33eb40708e3e81bf003c77a80070aa215849d28f3481a338fc7c18007154e3e9204ac4570aa2003c77a800700de4dc42b08fb11e6a07245b390a10f2e24642318e3e80df10f405e806f012a03fa037c43d017a3ec4068807900dd034621e83dd09b642946b487ed001e02f46a88d5301a241bc6d3878f0b3e16b430d82f101be3eb411d8fd71681037e2a8800f1dea001c27384c901be228479a40df887a003c2b081491a36012420e40d1887a1fb42a884db017a127c2548fad1d7e035c264807b1e6a01e40a4407b80f6003c77a8007017a03d40e48dbf052e2052037ce3f012a10f43f68551001e3bd401980071eca0344249849f09523eb40a48ebf01ae3cd40d0806f012503466b483dd09b61fb4849861b20de49f46bf841b0ec6357204ac43d0fda4dc47d7844d1f5a41842d989ec807b003c77a81a101ee1e443c980b9239605ec0078ef5034202f40e281c31f623e9c26e9173210200f201dc60b1f5d00c605e8031169e00c41ed8fad001e3bd40038e3f0066036c01d8433019613147d9844f172a01b201dcfad1c7e036c0078ef50066001c05e843d08ae019c7d990770f221e6c46f916d108a00ec03684c50996252c0678fb50d8a221c1598fb31f4a1b9453e406d91be02f42798c4b0db23e940fc8fb480773ebc0078ef503a63ec447781cf1e6900c67d68fa9006200ec0368095099218047d840959f66001c7d68e3f27061e6c42280db088613cc62586d7013a3e92036c0cb017a2a4201dc0311f523eb405e86011f62132401d889b1c7d00ee00380bd08864e0c06d80450f363eac42280892316226427984931f6600ec6d34047910e247a022d383251a04aa01dc6d9074e3ed2018cfa91f5e003c77a8531000e41dc443897a801f003c0188fa900763cd407d80451f5a045c02392831c7e02545c28ebe808f255c7984045801e00ec79a8047039e180c304883a807700c47d480471f5e001c01d80fd1eca01b40228e3f006e03447d681830f2245b42d4825e81a3011471f803b01fa3d940188fa9000e35446a981812706132c3c88fb522da31942a8883e80db00c47d480471f5e11147d9403b80623ea40238faf017a00ec21e84471d7238fa01dc0311f52011c00780bd1aa2354c01d8fb103a6180c2fe8fad022e484c71f809503023afc265933b074a3ed423082890bc644445d686a0807703447b280471f5e001c05e85530b521f1c85088570f2e1614297803b001e001c05e8d5312323afc99d806d074903460188047001e061c63f8d7500fb04c409780510fe501b62308d12806300c42e585450ece1d8c029800f07b601f42118c9d13ee237c82e81348063014c05e822500fa011c00780311f5a48a422a915714ca1504036850726ce043a036c07d001e1154532854120ce48a439c84d500a602f46a987ef0a26453446f8364806301b475f803107b6011c7d78007089a24643cd8845012a124c24b8fab0112136c8378da701a22f0436b80df01c63ed206fc0bd1f66312c7d282b3013a033a068c0bd0992132c7d88fb50bd617bc1d3843a812b001c0238faf089a24643cd88450f26472c06984ed0996131c7da8fab0112084c13f8fa480db011c7d7800f000e23547d680df1c7e036c226806d01f101f61ed80471f5e003c00380bd01e603ec07e8f351eca070403e8ebf074a23547d6809501a2050c3e3884501f203fe03c8e3e81f3003c46a8fad017a0e940238faf01b6113407c4095800e10f422c8e3f01b603e4036c84123b601b203ec0fb1e6a03f47b281c100fa016c01083db008e3ebc00380bd1aa2354c04a843d08b2115471f8fad01a624643c8916d0b5220fc7d8855103a6138463280cf1f6a0a5c589409581f63cd407e8f65038203cc0238faf000e03440a190a10f2e461471f82151231011e0078d511aa609dc02380951f52014c2a183db14ca232c71d80ff0b961a6426093b10c262f2204ac14b008e02f48c38e3f030213242638fb126e23eaa023c095017a003c8c38e3f04ee3afc01880d3000e10f422d845700ce3eb47d98fa90f36476c08b8845008e0fa427a8fa51f6a1b5c12a409584ee3afc05e91871c7e001c132860b1f5a025421e84571856126c7d44095812a3eac3058fad017a003c8c38e3f0fda4dc400885891f6204c426481811f52014c465821115f902563058fad04ca02f48c38e3f04ee3afc01880e1012909de0a580bd001e0e942e5933b09ce09dc2ca85890a861f3a13bc0bd001e0e942e5933b1aa606740984181801e001c08b9383251a2262007c00f03663afa07cc49309520daa01ecfa110623e92007d2131c7e00c40078fa9033e001c0d38f65007a3cd4798855113da03e47d68149036e124c24b906f1f5505267d68e3f089a15847d740f981a60164003860320c23ec47d581810b420a5c45484d519f500f600381c1007a180c3058fb11f5e16a43df914b24c6167c2d090611f55) (q (ReplayFast.packedGroup 6 0xfc71f8fb3089e003c77a803301b6019c3c8916d23b6139c46f83db017a2d9c41f81c91eca3ec42708ae700ca205201fc15101263ebc0458fad00123eac0078ef5000e3ea401f83d5087e125429883f71056209c0184093817a226a03dc88714dd01e626a8079014a3b542b84079896a081c6b0406f88a23ebc021c5612451004e07b8f648013002430580071f5a004c021918a80cb03247d68e3f01b6016405e80651f4e071c037827f1a3e338c7d0406f9f663eb40038fa50dca322c48e40659f663eb400382bf21023ed437986d91239010e8ad8046802b003c77a80f301ea0b9a009c0131f52001c02187912706005471f4043801245b42ae80df1f61005605e889b0011004e0048013012a3afa009c009009e02f425480a521520f746a985cd14a64d6a004c0091d7e05dc00a8fb100123afc234801300de019200ac07900123afc00a80a1017a074c0f24015801e3bd40048ebf00f212a47d484a51f5a4c2c2568493002a3d9407b80bd1aa2354c498800f1dea3ebc298803f087e001c021804d1c7e3e0c9c187930fbe44b41fe811d040a279a03cc4dd001e3bd400a8f6501ee002475f8faf000e02f403c8fa900f602a40538c2d033e007c71f899d079612243da80ad0b3e2a2203dc00f1dea01e47d4803f00123afc7d78007017a099403d801f008601349b18e3f1f0619b4223822d052e09347d081eb04861fd48ed938300ce01960328fac80f701e47d482bd09ba003c77a80151eca03dc0048ebf1f5e001c05e8d511aa602940cf899d0f6a02e40dd807b16aa062c1f5859f02f607040e18f351f4e2a4c90e407b87463544339407980123afc05e8d512152129c8a98cc5007b0e8c339401580123afc044800f017a01e47d884dd0b6607640678015033e48fc0cc8027003600a40848b87014a028c4098ce9095a092c1cd8a8f056245bc4a64015807a3eb47d780091d7e01e47d884dd0b6646ec7d4843f001e3bd4298803f03b202f404480cf000e01ec79a80f5133a1ed43dd87f1105a41bc359849307ee005404981a902dd024e336829706fe095c1238fa080f701e47d881d90b66137404480bd020607540ee82f5138217d203cc0091d7e06a40048ebf08d200f47d6806f0baa326c255860c80df38fc06d8012807b002475f8469017a35446a984d3094a00f47d8806f033e326c05292991c7e004c00f80d909163e943488c2680df073403785ad001e352c6a980bd00123afc25284d31f5e3bd403c80a52532235400d801f1f52221c0ca848b0a6227441cd8691140101e600481a91d7d01be0048ebf094a41ba01ec4a50b66143c11e8f9d003e06c405386910bf50026234807b00f23ec40e980bd1c7e3ebc044800f007a3d942d986030012067c41c81970212043201ec3e301a6003c77a81a1079600f40378fa880f701ec045c45d026d01ee0a884db01163ebc0078ef51aa23eb4004819f03423d940e680931e6a02d403d8fb1233a2d24359407b81ae13242a9807a816b0f8c26d87ed214a02d491f83b5032d02d61f184db214a35a43f68089004e006c08581090ada2ccc3594093839a3f1408192610c1901e671f80d3002501967d7800f1dea35446a984a5279a41bc6a5806508aa11747d48fb311d238fc29880d91f4a0a0c7c1862914a90196252906f07c6136c3f693a323de19741f0801108e1004e7d580131c7e3ebc7d6844d001e3bd4003803300ce1e448b688ef1e6a073c3cd8845099201b47d940139f5e003c77a8e3f000e004c280849f26163ea4024c447007314c44b040139f5e003c77a8e3f0066001c0328797104e004c7d484470a6200c644385868027134c00783dd20c226c46a580130a1a47bc9de86150835004e05e8455047500260078ef5000e3eb40248013006203dc7b280850126015403c8e3f00123e947d9844f0dca49ac4d08a4104ca09a463e8fa10802160492a400980f2003c77a803101ea3cd40098049016a0994004843d02920f6c9a48432801301e405a82651c7e004c0498055001e3bd401880f71eca021407a8f35001203cc0248fad01ae00e400380bd036e2464249849723b63eac1ee8b770a1e07c47d88fa1099208ac16f8fb51f4e072c03f409380262d7c0248093016b38fc0078ef5006203d479a80f3000e225c0a491c88063003c77a8039000e004c018806f00f238fc48c8793225a046417f811b0a5e225c13281b7092601246d3809300aa0ee431880b51f4a09a492a8fa0816b1a3405e8d1c8127099404580bd01a211bc135407996be004a018c0311f5e004c7d6800f1dea00e400380bd1f56125c05a8e3f012610f403c4093801e3bd401c8fad1f56125c06b80930f4e211443240b5889a06da018cfad001e3bd401c800701c2118c009cfad001e3bd401c80071f522d2c5428e3f0f421ee4009843f1f5e03fc071811b0a5e00c2009cfad1f52001c5a58e3f001e3bd405a8faf002614bc07f803081c7003c77a80f501ee3cd484a8f6480272a143d087b901ae00e40d78013023502d654287a10f72035c298899d002606ba024cfad01ae003c77a8039000e038c7d780491f5210fc2988a85035e1e8400981588093038c7d786d71f5a003c77a803900923eac24b84c7060e02d2024c3db01c63ebc36b8fad001e3bd401c800700de03e47d884c9016a2f042498e3f20de012422c923881f3) (ReplayFast.packedGroup 6 0x4a8c23d4045822601120c0c71326a236120bdc5c90b96140a081c37325d2040a0b7c0e7163905663718a2e80fb03f463f81a700f9055e1cf8211063505461b992e90b2202620a5c0551301035665b80dd01aa384a0a4c3391c0a0e0a068c0d1035221ba082c1050a9d05161cf82110cbd050e3a991631e5504de09488c0826b37dc1d9410d821a456a097c77d145d03460e680d081e31bac078412b887a0b2a08cc70b0231045e3918116811f023c0dc411d8382498a08dc023067d0016363800482331c0c20c41178ea62db2088c43d0725043e23f837c821b0dcc4bb81039bee026207fc035117e0982035caf700d503e61648a3281ef2c040ad80f59e3e110c78b40f39e7e394c0ad8efe81c727d448189f313ca160c4ca40e18b6e48b206fd31515dd036e1be8af481a7034c6ec85f081af221c47f40d183522b3205ec5e7135102d62e587cc815b2dec31b4015864a2edc7fd8e611ffe3b3c7e18007089a0052053cd171bee029c286860b20ee43341d9830c814f1a4c05a8635014e4cb437a80bd015a4ecc353808e817b454403884df26a102b634986070dea03b499680ad26820a0459240b5815a1a4c388870b219a182c30386f5262e0bec9a040ad8d26345c6ac860b0dea03b45c687110c0e4c5c9968fd7014e02b43e98b2480df1d5403740ad90de1b52053c0a712ba02b405386150a0e1bc2056c285014f1a4c30a80a716f62222053c0a70d261bd430486930c2a4a743a8872106860b943438d7125ca09e40378216814f0b9430a869317262a3468a86bf25964a7434986150d0e09c45c99144812b009c0c940938e4219aa045c4bd14e102061be835080df1c948f0406da2524dcc42c4049809201b43bb890a80db2484024c0491bee228a035c5951afa1202033c4411c3901960898111156d01260248bb706b6228c83b86450e9615bc386872700ca0d8c4cf8a2514462f7c75985170ab101965db8a0b133628245088eb30226211c42788510fb63e3428d81a30baa0e2c506404980920194451404980ce012427f80cd0196134c5db835b114637dc36981570e9601c4387806b0b620e84627831d00a201b41e4827d24fe07c4346825c80db2edc1ad85550ed614ca033c049019a031c065904f018201da024cbb711460d6c3a5870f00920e740358bed170d0126451835b0e961ccc0338bb71bee1d3c024855500da2dc40b3406d976e2884315890c80d72edc39f4067976e1b4a032c35b0e9641dc3a7864502f237dc21c404986b61d3c9624045925a24da01fc0d91b4200d43a4403b80761de401d896d06fa1ff401f89f104323e5201fc97900770b6c351821925a61ff45f5403987420b4a00ac8e51225003e007929d1fae1a4c28691fd0027138c6c6400f910e13a45d74009817e0acc48b40078072124c0098fa9002a11547d680091f56125c75f887b1aa60f6c0278007007e38fc21e800f1dea00cc06d80670f2644b40cf88791eca03dc08d852f096e108a01cc007007e38fc00a843d001e3bd401980131f5211547d680db00ce1e6c422800906d5004e00a843d001e3bd401f8e3f0066001c009879300d5004e0078ef500723ebc2988007007e38fc0048fab07aa0054019843d1f660fec7c180bd0fbe44b41fb849309323afc24e819f0352004c4ce4039802a00fc71f80091f56001c22d84571f5a01147d44015807e38fc00a8fa9047201247d8803b002a3ea401f8e3f000e00e406f90a10f2e4e0c0a54039807600547d4800f1dea001c7d78d250071012601d80151f5200fc71f800f1dea001c2ae85631f5e152c024403b80ca3eb4036803b04bd01b600a8fa9007e08e471f403b801e3bd401f8e3f0066060c1d580091f56133401d80151f520f540038791104a11d42ec896a807701947d6803b0866007c00a8fa900123eac05e8d511aa6124c24c80791d7d01960048fab002a3ea401f8e3f000e011201dc0151f5200fc71f80091f56001c26a80451f5900561ed803b0aa210cc2708fb124523eb48638b71007e38fc0048fab000e35446a9801500ca2e444a088cd1eca16fc2d08fb3089e2592032c4e11f6200fc71f855124523eb406d8fb5098a18fc0078ef5006600247d58081000e3cd40e4806d00ca3e9414f8ac480db072401f8e3f01b63ed402c80091f5602040078ef5000e3e846aa807f054a476c8d19253153e219c8f591430d6a1764275847880cb13847d88f35039200fc71f80db1f6a032c066805900123eac040800f1dea001c032879123b645b405c8b8b06563e9c1928ce1078214ac7b2406589c23ec479a81c9007e38fc06d863f001e3bd4019805900123eac0408007017a2a7c0328fa70556200c36b84eb269224a413292791d7d019606580cd172e4994139827517964c4c36940438022087a01dc03f1c7e02f46a88d531f6601947d680431e6a01b475f806f08a200ea037c00f1dea03d401f8e3f000e24643c8916d0286072412f406d8962013c03c4043a0ce48a426a8fb311be0f6c0078ef5007e38fc01980091f56020400380bd039e2a2c021806f08d63ec485b8297099a01b47d381cb011605147d280d91589022e7d38fb11f6a1dc44438bd880db135446f8009017a1c248b98b991aaa186c51f40659f66003c77a803f1c7e00cc0048fab000e131c06d844f00ce1e6c42280651e6a073c0364065800e))) (q (ReplayFast.packedGroup 6 0xa6c8ff87ab038235bc3c181e703da0afc3688c150f79066644382c2832f047c1b985111e9905f64938110823f4a3c1768725176e05f450d8c2301d61f240cb8121078e047c89782cd170e210c02887170aca2b0c0f78354823f047c9478c2314362edc07587c902420f1c26a872505da08c41118346823f4a3c6118a1b176e03ac3e48121078e0bb498881db0aca22b40cc811f03c906666cb81e482fb4b140be412185da1c94694812106a105f65db8aee82f715fc3964173a5da0c34322413f827e412a0a0c20b045e09448e7412d88f60c5c4d24127890e339a090c565068d03a613e927e81872efc4fe40bb91621ddc45a40818dbe28ba039c59b0a1a1a9c047406185de0aea021c06102fd005e7dd8fb70892390200ad25f0529004613381631dd1003e28e873d0176030c0bd800f00222bdc2c5895707fe00543888753139a123c038842d0e7a43e400b922b06a9005e02a8bb7029a420c0c94015801e1c8c05d80c3008600444ab873d0a3a10b44f140118e46147439e80bb0186010c007801102f600544f18956802b196c055876c8023172406180110e461cf4007851d03e6010c997821d002a153446f8b9c802b0044391873d001e14740f98043265e08740618dbb033a107a008c42f0862255c46f851d001e1d649978043083e02ec3a990af0e22030c39180111386082c03a87ad062e028442f40118a3a003c3ac932f0086107c59680bb0ea642bc28e800f0eb24cbc3ab8589046e449c4b3812d05620adc8ae400f8086030c05d873d0a3a1c8c074800f0046020c4c281730e39003e0748073002e1f941ff851d024e003c090898d02f61cf45db8723005a004485a90e306fa1d5c4df87c8802314740398017024e1f941ff800f024200b4074898d0b162bdc021817b018602ec39e8bb700221c8c0be8a970f2a10a422a84591b4e05040fe837d010206648a78d01142a1f8400a4199a56a0a320bec073002e26340bd80c30e7a15a44bf41418eaa064c038912f230d03a62168072802f01cc007858b15ee030c05d873d002214742e48547135e0ffc00b812d16c605048c680e90342187c53688c282831cf400887550eae1d4c1318ab9267a09240388c1d06722a5a074c17b01762bdc02180c30e7a004428e8723231a03a40be400f8b162bdc02180c301761cf4008851d0e464e540a08ab50c7a4e643b18759081e003c565894702f901ce893804300e61a742d34073808605ec06180bb00221474391819900e6007400f813f00962b540b988190c4a0d1c1be8f88812f40b481f84431d0d01ce0cc801100e6255c0088acb0086030c28e85430f0e0f6c2ea84e115ce107c0d08327165a025c14682b703be259a0d0c51d0e46463456f87f7002d06660088acb018602ec39e8bb70a3a1c8c0a6814f12ae014c039819307be00b40fe85e51379064e3a990af0f92446c03840438b92010c2c487590e2202c43a980c30176147431e8547267a01c419383af223d062e85187c8825b005c096417d8c4a22ac00e8baa82f7163439e90cc8187235c17c82f705da1c5400887230b4a030c0168589224e255c2e485212672101c32088b881d31a5c7a640c38e2a004439191270b921da410f869705f20bb438a873d0a3a1c8c0be828a8177235c06182f90d2202ec893875118b204b2039c88f01d201ca0a0c3ff1569030e061912681b72bbc0bf40c38e7a02ec3a8918d0186185434880110a3a1c8c0be8acb1745030e090801712ad02ee89387510a3a22b4310862305da2cc409f80110d22048c4ba909d0176030c0628acb078e3e8c18b87311a51003e2c7873d029a003c2948a97002e0ad4014801b08aa036c3ae87230ebe08840a08813097e468438f818b1e99050600780db0e4608840a6873d08aa008400d84290a5210b454b8017056a05ec0c587030ec21d740ec8397028231bc12981988317026c4dd417b801e036c39182210e06053439e8021004e14a42168017056a2a5c17c817b1b26371451b898682f71c0c3ae873d0d060d6206dc017224e0534294842d002e0ad4960800f13ba006c01380210052217c39e8455152e076411080db140e004494a868f01a2422433f88c881b7008400d82b5258214a4014842d004e1adc4ee81d91a9237dc0cc800306f9003e00780170052006c01080270e4218c442f4017821e053439e8df70a522a5c22c8021004e10a421682f90052036c39289750316005c007831502f6140c0c985e910ba2f3c3578bd4832737dc06d872500522cb44ad40db829a0be4013873d01b64f4a0c5cbb70e4a0c5c3e48664802f053417c80290036005c69487f31839043e00d8021004e2edc087819316ba150c5a1818b02620c5c53a4193821e262400d8d210342064c447819710020df20d0c3170156065a0c9c10f0262064c00d8021005214a46908989129e0be46d3841f102e02ac3d641938036009c209821c821f00a40c9899923c619e400d90a30e46048c2e7836d021e065e29482f9176e17e43e483468327006c8518529029a0be4014873d176e1c840c980170bf21f24049840c8327263c390801b2146053417c873d032604c432184130a16369c4be9369064e22ca0c9c373014e3d320c5c721082e18c435440a5826237a45bf92a3016238e2032c8f700ca26cc08a89a68147028c05280110bad061e27186b08307) (q (ReplayFast.packedGroup 6 0x5c428a4025804e00746db8a4d0841005e00e8d3d0eaa0f6c1768725086a10cc330822f0a3a1594988842106e60b3c7a6401187b64a3c3928017018210d4219801104160902008c00f0eaa0bb4392800b0022024c5eb401787b60e64947801701960efc684818f049e002a00bc3db004a34f41cc8755251e0bb400b802b0d4a4d7c35c811b00aa25141a685a5083d00ae1768399214e4a941ed80251a7a1c947a6805301fa1a5c016820b04820a4c0578436804b34f41cc82ed06e60e240a2812513862ce200bc3db1a7a0e643aa928f05da1c94127824b019e002c00d80110e3a005c1b9838914f2270c57d8a430231005e1ed928f05da34f4127800b0022005c4ba8f4d11f22ce4087869702ae48ac7eb87f8802f006c1cc875507b61c94352935f0d7209ec07489e3069a107c21885cf0981004669e83990eaa0bb4392813f02022f5c1c486b8801734f41cc875505da1c940168c9f0646014c32f935e8007000c015802905da00941f2801f0e4a0f8c005807115be0f9c35484390196030403b931518aa1cdc4f5859d0b921aac09481e48017000c1f383e5003e00a4012802b05da1c945db90a30016062c3548adf01bd002e1f18029004a0bb4392833b067231543aa87af22821f4489786190f561f040e080b30f05000e026800b015601dc8c28003225d002e008811f009a002c1768725002e0304897843508661d542ad8c6106e63d343928a870de5005e02683c7002e270427183bd0022047c005837307321d543928f4d0de626d49328768802f004408f804d06720cdc005837305da1c941928619086a10cc31f85510ab6157402b819d115a318404980170d9a01e402e8f5d089238a202ec07f089201740e4809680ff3a0c5918e490faa07b43798d6f246e38c202ec05d0892025c8208fcd09a2466c3f58785214201fc031814680f302ec19290251cde40847a98887055213440e4865700c60f5a02bc011009a1864219855d0ab6154421a863f023e0ce419b800b06e60bb4392832500ae157c1b38c610d9a01e405082b124ca2072050c0bb0de61f5458080971f963f847dc81c9099207b406e91d280f3110c2208b011c863a1c28281c909923a241508e4b233607b43c28d6f00fe38d406e92371ca5015e3e584410ed9013694782ed0e4a01e43f6924d00e20dbc03c843301961fb4038811f06e64a3c392859d009a23b4478878a809b02ec08f837300f2167421984c50196030406387ed00e2493421b90c700164a3c176872506b20d1c1178167209614fc09f82e326461bcc3ea8b0100b6071c02b804d03ca067c05080d50a6603dc27b8e8311ea3a22050cfe71fc23b1c72980f31695015e8258aff11ce015c66780a880f34a3c17680110ac2156c1ac807908622cb405140798e4a35a421a8071019a1032008c00b258a27aa005c11f06e60bb439284d51436308c0758551033a01e405080a300220314064823126fa15942b4814d0cc2318401682c11e9a26ac41d887d001600e2051c2ed0e4a15842af864726f9004608f8a1b1846065c26a80eb0aa2067403c80a101460dcc1768957033206541cc8313062a237c95780cf029e4df432588950dde1f5407881111652004429941999436255c08f8c23032e13540758551033a01e405080a306e64a3c17687250eca237c067814f0be608dc9be877b210e0dc43258b45102a33ec94d856b1b9237ec0cc88870cae03c422884450afe2c1c6034199a53603840cc935f009605f20ccc3170332195c13380111c450666199877706d1065608f8a1b184613540758551033a2c82051c4d506e60bb4392839f040e2494067814f26fa08bc3238527041e028c025935e81431c940ca8b2b0141065603c8c2314360bb43b383a1073e4adc118937d0ad2158419640a1823e135461180eb143615440ce872501422c5416d40f183322762070cb11132a260c5b240a180f2047c26a8c2301d6286c2a8819d032e0bb439280a1115a15949be8231162a0b82050c0f11846286c26a82ed0c3e191c9be814d029e00b46808d1f041e038404f89bc80f3047c26a8c2301d6286c2a8819d032e1c941e383370672270403c8b8f05620b8407886e9118a0e7c20a889d210d01e60cb84d5078e270408f8c2301d6286c2a8819d05da1c9403c80a1032a075c0d083130352068c013861f114a2e020d4c2071795068626a8197032a206c1e389c113be028408f80790672308c0758a1b0aa206741b982ed0e4a028c1008527005a2ccc30980fd26be4ee43b383a1138a000435587d502221d020cac11f032e01e426a83c71382308c0ca83a103420c5c47c8c1b0401068630481bc832b065c58440a3873e0652050c11f032e13541e389c106720cdc6118a1b251e0bb405080a316110656103829481470e8401c8609077502864ef896f0c06182c3c3407989aa0f1c4e082ed0342075c03c801b009a00e40ca4079943606840eb80af09aa206c1e389c1184603ac2a8819d06e60bb43928079096612940518a95004e068c0508b348347149c309821a81474d7c1d080a2834313541e389c1184603ac50d8551033a0bb439281a1034606a4025831711f2149c36680a283530bb450d81a103460f1c15a802d009a069e01c8b088347212461141a1878e1f120cec63f064a1d543a892fb103e050c59688330f5a1ecc19c87c10f5e) (ReplayFast.packedGroup 6 0x4e242168d45006a00246cd80d9087a01a43cb88270f26472c3af87610eba14040168037034a14c40b48030806f180c7988dfd0aa633fa016c75f0ec21d740b581a5075e35140048d9b0e421d84391875d052a32b41368f33154a2a82011c4d50ebe1d843ae817f00ae0a3c03a855100a605ac0d2400f8c16180c0058c7b1a8a00246cd8df920ce015c00781870d963604336803e801f002463d8d9b1a8a371c6fe8e0301b200d414e81cb09a2003a00ac02318d6010462b400b802a002a006c7210e3e1f82005c00d005a002c02e80090e421c8c392845b18ea36546ea80d9006e32ac3c991cb00723354096813104ca067c04888fb194d00e601b843d0e421c7c39187250fc2035c31f842d007233e40ad8046807300246ca807900da357c1928070801b00b4005805d0e421c1c3b0871f0e4601fc01c8c6b001a3134298816b02be15442bd8c5117220e0c2808c0318ce0e4454c8bb080731c843918725030601fc0b48163087a1d7c390871f0e461c146668cb5006e0524443808308fa2e444a086030b7200e466b86511609020e66487210e3e10b42b48cd70ede05b203fc71f008d00b6005843d00ba00243af87210ec21c8c3ae938918f6366c01b80d9005a069465f8d6505363e5c3cc878d025a09944638ab2805b002c22d8df902d6154463d81690e3e1c8c016407980121c843b0875d0e4a07bc19e91bd00b3253410c40398012330c192833d00e232f2006c7210e461c940c1400b80ba05fc00487210ec21d7439284d500ee31ec6cd805701b2013410c8b7d086a10cc31f85510aba15846fe8cff039200343258d65001613346f393a311fa0a42005c29b0e4a002c1928374801b07240048d9b01b201643af87030dfe1d843ae8e030c9e0a7c2688039001a0694850815b16cd01de390871f0fa901d6390872308aa232a00ac05500121c843b087230eba1c9410c8b7d195e108c258801480bb0ec402e8db280e30a6c65d8f9680bb00240ac8d8680af11442238dda809b37542248df8804700dc01a8d348033221c43840098012020c00c8087004644045d4403980a20b52016c47d0ef2195a004c88700721c7c07687210e4a00b400492d2805b03b4026800981360b8404d87030dfe1c7c39280cd055e00241be802c809b1c943908219065d00e64db809c805b1c0c37f87070ec21c7c3ae82b1055a2e4c1598351071e25441818dca8057173417e4025915e42ea010c71b1af5006e30d88db17c21af43a8871f1002456c49d89d3237a0cd422d8854802f0bb40a0813e801f02ec430400d81761e02005c0bb07ad001653f80f913e9000e001938510fd000e006800b000601d400283db251e0bb4392800f002e006c1e3912f193e069c016401b80060f6c176928f000a002c006801b004a10d400b8075001e1c941ac83530146191c7bf8231068e0dcc45289330ac6008446f894480430f6c21a877f009e014c01c935f03361d941cf80ad04b6106c6fd8dc9037e4adc4e2817d0faa038200dc01707b6001403a800f251e0bb4392828f161a015401c886e802f0f6c0028075001e4a3c17680210036005c1478b71218e033406080cb0c320d641a9864706e6271c210841d26d648d427d4017800a0f6c94782ed002e0096066861908622d5a00bc3db000a01d4007872512aa008417684350c262af41a6400fa51e0bb45db87510f92050c1ac8619086a10cc2a8819c801b000c00283db251e0bb4392800d001e0534083828f0fda1c7430c8070801f01d45db80170aca22b43a88192801b1c4438b8003000a0f6c94782ed0e4a00341478b71218e005c30c83470c2619c48f1837310ba3d32006c7110e2e002c00183db251e0bb4392814d029e15840068435001e0f1c19c927700a62d32007c5610006002c0a6814f001a363c1ed84350c36184c17687250e2e1c445458005251e0484007842113323b0c20d80250032013c01c935f017e32343b288f30a11003e6c786130e221c5c007814b11be26e44ba876726bd009638882ed0e4a1084761801180720792006c711000a0f6c94782ed0e4a031c06686190862427464f823500a6363c2fa83cf26bd002e001800507b64a3c1768725003a008c013800b0e22187c0fd8d0703ea07fc57384371ad210d44708c23153a285c0b880cd0182032c30c800f0b9e0b1c92d82d90bea0d6434a83730ac204ac00680e28017009c03a83db251e0bb43928bb70016004400b856503261c7200bc28f0196054a008c00b004e008c00e800507b64a3c17687250022005c6db842120ba2dd41b9859d114a157c85780710fa21f0405884a30f61005e956802707b61c9428f853d0a8642bc38e932700e245043e887c122f218643c182bf22650046011800507b60bb400880170ba215f40948549051e2dc430c8370802f21bc2b38435086644c40c08abc80230f6c01180248017008c1ed82ed001610d42198b310049002e01180c10196136c560888b0d1e285a002c011000a188c00b8259168d00160088d3d0eaa0f6c94787250016006c8fc802b16a625544e3828f000a2862015d1f900360e641ed861b0c2a1a141a6937522c100461cc875507b64a3c1768725002200ac0058b692666025408580fd03121c741c4831d26be18c41db402b8022005c2718027003a34f43aa83db05da212421b8025022e463457481f503fe)))) (q (q (ReplayFast.packedGroup 6 0x2203dc525001101e63a9800880ef1d1c0a84075875a282a01dca5b142200ec4ff40718a1a03aa036c3f102fd01ae2ea808e80d319540bf40678eaa0bd4011405d8d3a12fc59784b880b317343a8868b004e14344a9859521aa19240da8d4b25224e541a087170cf61a0202bc3ef02fd015602487c880831a54013403b85fe21b44d1834b0a32145c004867514c1007e3ba801f014e28ba00fc59b0eea165c00f841b14e24ee451780490b3605fc2cb856f022a05ec18282e9143e080c045803b005e0e6c098860505ae010200fc17f003e0fbc5f780a717d101361028308809738bc2d08e6c808f106c02a834d0b961a745e24041808241640338e1e808303d47114007800e029201ec007007900fe00383868077001c0464039800e164a01bc007068900d60038e388067001c5574031800e15c2017c00725cd00b60038c54804f001c3b44023800e1c7200bc7e7002e1a7434786fa802f06442e7820d0096102468691470e3616542018023002e07dc035837b1385008e204835f032206cc5a440178a0210242e78af700461a7456c80230d3a2dac04f85cf081234342468b37004e22ec0168547002e42ba016c00702460bb439d853f125642ba013c0230d3a2dac04f84090b9e47c42ca810480471bec0c884090d1e2dac0bb8027000e1a3c5b5804b0812173c68684b9090a008a013c53f08cd008e872894f0812173c57b845b15b1007e4f4817e803b19640bf4019800e061200ac0030131004e275817e801f0fcc0bf400d800e02d2005c69700261bb2004ca2714cd001e003871f26a5001e1d88db30012361c0038da90dca002c5174007800e117438f800b0e421f546d9400b8e421c7c391800b0a1a141c0bf841b1b46221c3294007800e00244dd801d001e05fc006800700161144011400d801e15bc0bf800d18d6009c63d400d801a001c3908723277d003e007801f18e9003e00780090e421c8c00c801f1b2a375420d908507b62a2c2498ca713324ca467c8cd5002a34fa00cc00d02fe112400785ff1bf1003e00f8019001e0034003850702fe1c84391841b00ae013200fc60b0019007628680068033001c286800c802b09b409d400f801a001c37f8705002a006463a856d001d006600680070e421c7c391845b0a0e106c00c8c6a802b0034003871f0e46005463a85610d7500560048c5f000e1d8438f87230eba1c94007855102d6313407d91111bd2312414a8c5704da0444286817e801f1c7c391850d07090036003800b801226ea003c00d00160024390871f001e18fc00a8a2f000e317c6b58d4d259e46bc8ac8791003a198c6cd401d80121c84391872518d201a4695802f00664a8c0998cc2800f1c7c5178015001e18fc006800b00121c843b0875d0e4a007c10c92a3129a00740f3802d259e001c6ad939722b21e4401886631be1001e00492cf127e1c7c392875d00121d843908219129a079c00e92a30c7e1ff4018879122b24e5c1be800680631c8c3928069006604cc482402d945e002c01640158e4a005492b800b03e232bc02a8051005e1c8410c8265145e00c4016875d0ebe130c390871f0e461c9401a8ca31ba6334423b843d01a6221c06140358dca376c11f8793239631e465640318012364462f8c931b16091411f4015801e18fc006800b00121c843b0871f0e461d74517801f1b22317c6958d4d006a07a400a8d9b04ca0a543ea86631042082421387910c5245646c58229009e115c05b84231b2a124c09c401f945e002c00f802d98e21b9463d401f801a28bc005801f1ab61b946b2401f801e1c7c517801f006a18fc0058721273a45643c88f97087a198c6f88031047e42146ed401f801634ec3728d44802b1c7c39087250075003e00580090e421c7c3f08d9b1be21b9c517400d80121c843b0871f0eba1c9400687e1216a003c6a2828d1e4e4b4a007c0090e421d843ae872503de0162006c00f001a002c3258df10102380a007c00d0012366a006ca2f0012003400586e11b2100360058a2f0db61b943258df28017002c007860b005a00dc0068c75003e0052006c60b001e00b401b800b001200346ca8d2b1b1618a400ac7210e3e1c8c3f08a6f14aa10b452e400d801e00b401b800b002a10f4390871f0e460364034879122b200343f0863f0a02221c5378a59149e0fd469a939d1aad003601c802d087a002c01b801501b2003c034879910c61c84391800d0c7e192c2168a2f0db6351c6ee86290ae6199a01cc00b0c1634fc00780371baa18a4390871f00f500de22a802d80ee003a013c445089231d200fcc570c5231aa006c00d001f00b422d800f09fa00b2007cdf9003e31ec016843d001e002c00484551b36351400a80d900d21e443c9915923964e746b280371b0200fc33686cf004e380c3378de6806f03bc8b940278012366c6d393cd09263ccc656401f98f600b421e800f001600243af87610eba18fc22a93891b36005406c80690f261f7c013918b0876379c00f83d3006e069429883f70926126465680e51ac207446e6828c806f1c8c39292fe804f00b421e800b08aa31ec6a280091b3618fc007875f0ec21d742a8816b034a00c402580268063002439087610e3e1d7439282950075009e0138d6501fe0c949e540278e4a1c145798027238900b63058c7b004637e2007c60b001e002c63d8df90046) (q (ReplayFast.packedGroup 6 0x9696c8d168043166c68b401f8b22345a00ec7331a2d006e68b84e90fc500663bb80048023420c073912b0021005e1ce8083015500262e683c30c020e74041800903c20082009c013277100562cb8d168027345c02480151cb6360c009401597a2345c024921309224b147828f4302be166c7fb401380be345c8ab80131282089a009cd170026165c2cd9157000601246d59129230a04c47a18e5b033e17340318043000a2f7c30081b3036a01f47fc8ecb00563da400a80a72702026a00aca2f002a3f642db907321020acc4af401580b60b1416480910f3a02e42ef85db0239004e68b915700923fdc7a380131e0a44a47a181632426396a009c16902be396c2488f42801b200468b400b802a000a002c8b71466002c00b8003000a296c0578015025e345c3458072800b345c00280172772009c0068a710026294429783f50032006c2ba801c8033345c0068a71000a004c00b802714b629441fa801b12ee29dc3078a110032287c17586fd003b13a4530401980320034002801705de0e641ed85028033345c00b802714220014009800d14b629c452883f527720064177839916c23d5409e8df714c100661e1801880374ee40148061012a106c00cc5552009005e68b800b000a29440068a71002621b44ff80190b9a00f44fa801b003a296c00b801e803b00144ff80130039006e68b800d001629c40028a5113fe00642e6803d13ea28cc436897714ee005c52d8059025d005e0068a71000a29441fa804d2771002e00b801b004a296c68b800d14e2001452883f512ee29dc51989ff10da4ee4026877d13ea28bc286800a804b345c00b81728037001400b89ff0026006c52d801d815e29849dc8093016602ea00dc0172772345c00289ff0026029405980950e6a02ea00bcd17001a29c4009800514a2000c01393b9002e01b41d9802900c202bc2aa8a5b0836025480240179a2e28cc00b8a5b026e021c09740179a2e009c508897714ee1cbc00293b9001a29c40098a5107ea00fc53085170aea04f446e8025108e28bc428850d00d6155a009cd17000a29442b785910b36165c9dc8a6114b6015c46e884b10e620bc00b801b14e2029c3468615145e004c00e8a7722e202b450c401b9a2e28cc04c8a77003604ba00bcd170b2229842cb8a5b0a2e166c2b7800514a229ec0068a7126ee01a453b873306f202944ff400d80fe28ca002ca3300fe00144ff8a71001a4ee2002cd17116e28cc00280bf14661a5409740059a2e005c52d93b9004e000c2e58095258a0ecc01480610b2215543f48461006a1a5416880051fb500d668b80270052155400183b30b22018401a803a802f345c00180af002e0eca01dcd17258a4ee404a87e91e1a16c408989a2806b345c18a92130f3e280200fc80114ed006668b82ff092602c452d83f5003e462401d400d9a2e00644d188b7001a3dac437856720ea2364187400d8162296c024800f012a003200ccd170162296c08a80490032287c908880d01862134007809512c614dc03c8517006a164453040c39a2e22dc519859b006a1d5c05fc073025d00d668b8019006a37dc68b8a1f05d20bfc0248a33097a0c04403881114c20cc48c48a1081772984024894114220dd444140b39a2e1cdc0528a5b01630bfc04e40a59a2e0bfc00f90cc801b0bfc0d6846d143e003425e409d82e6345a043cd170b3220042e4850d16e62bac5e1407f814e04ba03dcd170b221cd403f807b010e193204dc41b08ee3fc204cc0690651014e029877e812f455c68b406f8eda1f2c04c87dc809701bc04e804b0136025c0588e308137406c2d08f728097026c04c804a813b027404d80991ce502767408097204101be0528935013a02ca02acb71262a01547f4406180520f0a02ac09d1fd501468ad8d168007345c3a78003008f009c01485548007345c013800307861d3c0144003804e000a01bc09b1fdd009e9c28d168007345c0019157006e4ee40238319225201442cd92c500aa1dac30380270c66012406d4047928201ba01bcd170006455c01b93b9008e1a941c6806e808f345c9dc80370006082c8ab912900a2165c2cd92c500aa1dac23083af008e018201bcd170006455c1a48155006e4ee4037d12b02b900de68b800312720c648ab834902aa4ee402885970b3619e49628055177600dc030c4771cc63fa40b08f4880a3484c0b240039a2e1d3c68b810d1a2e455c001859711c62242001c0030fe6155468b92c500061fcc1e1915700c201448d88c4e80c30c7c179815502ba4ee2028cd1722ae2eca01fcdf71a2d00a668b81351a2e455c68b82ef07320c6c5c380510006018469e803f0e6610e421b8b71019a032c01483c91af6049c13e926100dd00fe3aa802d007e00e486380cb14d2297a05bd0771a2d027e9768d168083174c020401d803a027a02ec41b0fda48a41ed805c816b1e9419040b39ef640fc2d09032816339e42d08e80815f447468b404d822a0132055cf91001102060418081011502a678580a916e23c0a054c099262a3c12052ce87167638d2051c77714490136026880b046502862ce81790e95027e229817e813b110c0bf406380c605fa04dc44f02fd0266220817e812f11240bf40958afe05fa049c57902fd02362cf852c801316e4004408b8b760022043c5eb0011020e0c680088103171c004407f8b82) (ReplayFast.packedGroup 4 0x7401587ed258a181c3008043006a00dc022806f0012073406884bb002e31cc0d580310d3e008c67d84330c3a28ea011d3230d85005e001802b008600d417a802d0072431c43793230de61a7c01940138006003400f801d00561fb496286070c02010c01a809d006e1d4430d8013008a0024011801705ea019c0168039011a020443740178c3600743a880230ff6186c0f081e3002e0e9c44a86888027007c20d8ccb145a004a024c2db219e0b449284045810a02241a78008800314cc000826e806f029c5dd4017803a186c4b9401389b6032c060868f1115000e5e8809700050026025808a8007250405b8021012e005405080490006025c05b802117b610e436980551cad000e00180b7002a002409880970042004c02480a880270f3403283ad0bce02f40228a22801302dc01092c500a6004c00480b70092008400b8555006e395a00bc0b70006005404b8021002e4bfc0288436802f002405b93b9000a01242e6809702ba180472f80570bb2005a02bc0751449002600280b72772012404b86010da6002402b8e5f0bb2028a02bc0b7002a025c010800325fe10ca029c60b016d008e08581090045001e97f8669000e014a026ca23001e015c5bc40438206345a01fc0771a2d00f63e98d1680771ffc68b40359562345a015d2e91a2d))) (q (ReplayFast.packedGroup 3 0x451580091776001405393c4801300440048a230eee00240088a5a8013004c9dc8009005601a4007809513f5004e00c89f88023000400880af0b9200542a3801316e10046386809e80070094015800303a61c3c008400380060094286801a80270ffc057800120ce2d6401d4003807e000a004c30d0005001e0138060800300343058003006e003400e8043013a00ac00f86010c0e4b143f6800100ba01bc00481cd000e31cc01e8bba800f00343038001005e2eea000c003001a007c00e802b258a010c04e80370432004c00b800708364eec1a68ccb119601248e480cd0046013c12e8000802f000c009800d003e) (q (ReplayFast.packedGroup 2 0x1d9c1d0816f0011002e004920d016900265dd80070042001c006850d0036023a003c01917764ee40028007258a0004009879f014e00241d08041001e00445148a2b00d2401a004c009012a004c002800b0052009c4cf8a03142605d403d4013808e0012008c0110099003e008841a8013004451140058032) (ReplayFast.packedGroup 0 0xbbb000a00040048007004201c4001802b001a273c387800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39224 : (runProg 6 (evenMask 217) (s39224,get4 s39224 0) p39224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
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
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h99 h112 h116 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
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
  have u128 := (R u64 Z3264 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s39224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,Z7765,(R u1 Z4 1)⟩,⟨Z859,(R (R Z5088 u20 20) u84 84),Z859,Z859⟩,⟨Z1741,(R Z5767 u127 127),Z1741,Z1741⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6708,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R (R (R Z5192 u20 20) u84 84) u127 127),Z1113,Z1113⟩,⟨Z1900,Z6030,Z1900,Z1900⟩,⟨Z2766,Z6875,Z2766,Z2766⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4750 u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5432 u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u112 Z2067 112),(R Z6228 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2950 121),Z7128,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z625,(R Z4873 u76 76),Z625,Z625⟩,⟨Z1461,(R Z5608 u96 96),Z1461,Z1461⟩,⟨Z2258,(R Z6486 u116 116),Z2258,Z2258⟩,⟨Z3319,Z7394,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,Z7809,(R u65 Z28 65)⟩,⟨(R Z916 u84 84),(R (R (R Z5115 u20 20) u84 84) u96 96),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1762,Z5826,Z1762,Z1762⟩,⟨(R u121 Z2550 121),Z6744,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z293,Z3866,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5268,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1952,Z6080,Z1952,Z1952⟩,⟨Z2825,Z6897,Z2825,Z2825⟩⟩,⟨⟨Z473,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z473,Z473⟩,⟨Z1339,Z5484,Z1339,Z1339⟩,⟨(R u121 Z2117 121),Z6292,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7167,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z657,(R (R Z4918 u20 20) u84 84),Z657,Z657⟩,⟨(R u126 Z1545 126),(R Z5641 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2310,Z6536,Z2310,Z2310⟩,⟨Z3375,Z7568,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R Z7848 u116 116),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5135 u20 20) u84 84),Z1044,Z1044⟩,⟨Z1830,Z5869,Z1830,Z1830⟩,⟨Z2620,Z6813,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),(R Z4312 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,(R Z5341 u96 96),Z1177,Z1177⟩,⟨Z1975,Z6124,Z1975,Z1975⟩,⟨Z2855,(R Z6980 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z514,(R Z4811 u76 76),Z514,Z514⟩,⟨Z1378,(R Z5519 u96 96),Z1378,Z1378⟩,⟨Z2171,Z6390,Z2171,Z2171⟩,⟨(R u64 Z3088 64),Z7248,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4983 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u96 96),Z5677,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6586,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3425,Z7648,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z156,Z3753,Z156,Z156⟩,⟨Z1074,(R (R (R Z5164 u20 20) u84 84) u127 127),Z1074,Z1074⟩,⟨Z1857,Z5988,Z1857,Z1857⟩,⟨Z2680,(R Z6846 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4472,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5406,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6172,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u64 Z2895 64),Z7043,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z554,(R Z4839 u76 76),Z554,Z554⟩,⟨Z1398,(R Z5580 u127 127),Z1398,Z1398⟩,⟨(R u99 Z2224 99),Z6436,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u126 Z3206 126),Z7289,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z5059 u20 20) u84 84),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨(R u65 Z1695 65),(R Z5724 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2423 u48 48),Z6656,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3491,(R Z7710 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7775,(R u1 Z9 1)⟩,⟨(R Z887 u20 20),(R (R Z5092 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1749,(R Z5785 u127 127),Z1749,Z1749⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6717,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R Z5221 u127 127),Z1121,Z1121⟩,⟨Z1919,Z6040,Z1919,Z1919⟩,⟨Z2771,(R Z6883 u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5439 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u112 Z2071 112),Z6244,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2954 121),Z7134,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z631,(R Z4880 u76 76),Z631,Z631⟩,⟨Z1484,(R Z5615 u96 96),Z1484,Z1484⟩,⟨(R u112 Z2269 112),Z6500,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3324,Z7512,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7813 u116 116),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1796 99),Z5833,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2576,Z6759,Z2576,Z2576⟩⟩,⟨⟨Z297,(R Z4020 u76 76),Z297,Z297⟩,⟨(R u7 Z1148 7),Z5289,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z6090,Z1957,Z1957⟩,⟨Z2830,Z6903,Z2830,Z2830⟩⟩,⟨⟨Z485,(R Z4784 u76 76),Z485,Z485⟩,⟨Z1349,Z5499,Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6356,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),Z7184,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u80 Z680 80),(R Z4939 u96 96),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1556,(R Z5647 u96 96),Z1556,Z1556⟩,⟨(R (R Z2320 u46 46) u61 61),Z6550,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,Z7589,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1050,(R (R Z5139 u20 20) u84 84),Z1050,Z1050⟩,⟨Z1834,Z5954,Z1834,Z1834⟩,⟨(R u99 Z2656 99),Z6824,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z330 71),Z4340,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R Z5349 u96 96),Z1197,Z1197⟩,⟨(R u7 Z1986 7),Z6134,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z6995,Z2864,Z2864⟩⟩,⟨⟨Z519,(R Z4818 u76 76),Z519,Z519⟩,⟨Z1385,Z5534,Z1385,Z1385⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,⟨(R (R Z3118 u116 116) u128 128),Z7257,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z5000,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5686 u127 127),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6596 u116 116),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3441,(R Z7658 u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3757,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R (R Z5178 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R Z2691 u20 20),(R Z6854 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4645 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5416 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,Z6188,Z2031,Z2031⟩,⟨Z2914,(R Z7051 u116 116),Z2914,Z2914⟩⟩,⟨⟨Z561,(R Z4847 u76 76),Z561,Z561⟩,⟨Z1406,(R Z5586 u127 127),Z1406,Z1406⟩,⟨(R u99 Z2233 99),Z6448,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R u126 Z3210 126) u128 128),Z7357,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5065 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5742 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2427,(R Z6668 u116 116),Z2427,Z2427⟩,⟨Z3501,Z7733,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R Z7789 u116 116),(R u1 Z15 1)⟩,⟨Z908,(R (R (R Z5101 u20 20) u84 84) u127 127),Z908,Z908⟩,⟨Z1754,Z5792,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z6725,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z268,Z3825,Z268,Z268⟩,⟨Z1126,Z5231,Z1126,Z1126⟩,⟨Z1923,Z6056,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z6888,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z452,(R (R (R Z4758 u20 20) u76 76) u84 84),Z452,Z452⟩,⟨Z1322,(R Z5453 u127 127),Z1322,Z1322⟩,⟨(R u112 Z2076 112),Z6260,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2958 121),Z7146,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z641,(R (R Z4900 u76 76) u127 127),Z641,Z641⟩,⟨Z1496,(R Z5622 u96 96),Z1496,Z1496⟩,⟨(R u112 Z2274 112),Z6514,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3351,Z7526,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,Z7833,(R u1 Z36 1)⟩,⟨Z961,(R (R (R Z5125 u20 20) u84 84) u96 96),Z961,Z961⟩,⟨(R u99 Z1808 99),(R Z5856 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2596,Z6774,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),(R Z5309 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1963,Z6098,Z1963,Z1963⟩,⟨Z2839,Z6911,Z2839,Z2839⟩⟩,⟨⟨(R Z489 u76 76),(R Z4788 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1364,(R Z5507 u127 127),Z1364,Z1364⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z7205,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z686,(R Z4953 u96 96),Z686,Z686⟩,⟨Z1564,(R (R Z5651 u96 96) u127 127),Z1564,Z1564⟩,⟨Z2334,Z6560,Z2334,Z2334⟩,⟨Z3388,Z7594,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1056,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1056,Z1056⟩,⟨Z1838,Z5962,Z1838,Z1838⟩,⟨Z2667,Z6835,Z2667,Z2667⟩⟩,⟨⟨Z334,Z4380,Z334,Z334⟩,⟨Z1206,Z5367,Z1206,Z1206⟩,⟨(R u7 Z1997 7),Z6150,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2875 u127 127),Z7005,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4827 u76 76) u96 96),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1389,Z5547,Z1389,Z1389⟩,⟨Z2189,Z6410,Z2189,Z2189⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7266,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5019,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5701 u127 127),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u126 Z2393 126),Z6608,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,(R Z7683 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3778,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1103,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1103,Z1103⟩,⟨Z1885,Z6010,Z1885,Z1885⟩,⟨(R (R Z2741 u54 54) u61 61),Z6859,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4732 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z5420,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2054 u48 48),Z6202,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z2928 u128 128),Z7084,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z603,(R Z4857 u76 76),Z603,Z603⟩,⟨(R Z1419 u20 20),(R Z5595 u96 96),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2244,Z6460,Z2244,Z2244⟩,⟨Z3231,(R Z7368 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5070 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R Z5752 u127 127),Z1724,Z1724⟩,⟨(R u112 Z2432 112),(R Z6682 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3517,Z7743,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7796 u116 116),(R u65 Z20 65)⟩,⟨(R Z912 u84 84),(R (R Z5111 u20 20) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1758,Z5812,Z1758,Z1758⟩,⟨(R u121 Z2542 121),Z6738,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,Z3840,Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z5246 u96 96) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6892,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z461,(R (R (R Z4763 u20 20) u76 76) u84 84),Z461,Z461⟩,⟨Z1331,Z5469,Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z6276,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,(R (R Z4904 u20 20) u84 84),Z649,Z649⟩,⟨(R u126 Z1533 126),(R Z5629 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2282,Z6524,Z2282,Z2282⟩,⟨Z3357,Z7535,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7839,(R u1 Z40 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5129 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5864,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2610 u116 116),Z6795,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4197,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5326 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1971,Z6108,Z1971,Z1971⟩,⟨Z2850,Z6949,Z2850,Z2850⟩⟩,⟨⟨Z493,(R Z4799 u76 76),Z493,Z493⟩,⟨Z1373,(R Z5512 u96 96),Z1373,Z1373⟩,⟨(R (R Z2161 u46 46) u58 58),Z6380,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3058 121),(R Z7225 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 Z692 80),Z4977,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1578,Z5661,Z1578,Z1578⟩,⟨Z2344,Z6570,Z2344,Z2344⟩,⟨Z3415,(R Z7610 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,(R (R Z5155 u20 20) u84 84),Z1067,Z1067⟩,⟨(R u99 Z1848 99),Z5976,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2672,Z6840,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z340 7),(R Z4420 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5381 u127 127),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u71 Z2013 71),Z6160,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,Z7030,Z2884,Z2884⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4835 u76 76) u96 96),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1393,Z5562,Z1393,Z1393⟩,⟨(R Z2213 u35 35),Z6428,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3198 126),Z7278,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5035 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),(R Z5707 u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2413,Z6620,Z2413,Z2413⟩,⟨Z3456,Z7692,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3795,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1107,(R (R Z5188 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1895,Z6020,Z1895,Z1895⟩,⟨Z2757,Z6869,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z398 1),(R Z4737 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),Z5428,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2058 112),Z6218,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2946 57),Z7107,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z620,(R Z4865 u76 76),Z620,Z620⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5602 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2251,Z6474,Z2251,Z2251⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7388,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5075 u20 20) u84 84) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5759,Z1735,Z1735⟩,⟨(R Z2453 u127 127),(R Z6694 u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3524,Z7760,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7771,(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5089 u20 20) u84 84) u96 96),Z864,Z864⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z6710 u116 116),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3806,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z5206,Z1114,Z1114⟩,⟨Z1902,Z6032,Z1902,Z1902⟩,⟨Z2767,(R Z6876 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5433 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2068,Z6232,Z2068,Z2068⟩,⟨(R u121 Z2951 121),Z7129,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z626,(R Z4874 u76 76),Z626,Z626⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5609 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2262,(R Z6488 u116 116),Z2262,Z2262⟩,⟨Z3320,Z7491,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7810 u116 116),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z5117 u20 20) u84 84) u96 96),Z917,Z917⟩,⟨Z1763,Z5829,Z1763,Z1763⟩,⟨(R u121 Z2551 121),(R Z6746 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z294,Z3868,Z294,Z294⟩,⟨(R u7 Z1143 7),Z5275,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1953,Z6082,Z1953,Z1953⟩,⟨Z2826,Z6898,Z2826,Z2826⟩⟩,⟨⟨Z476,(R Z4772 u76 76),Z476,Z476⟩,⟨Z1340,Z5485,Z1340,Z1340⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7168 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z4920 u20 20) u84 84) u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R (R Z5642 u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6538,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,Z7572,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R Z7849 u116 116),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5136 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1831,(R Z5870 u127 127),Z1831,Z1831⟩,⟨(R u99 Z2651 99),(R Z6816 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z324 71),Z4313,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5342 u96 96),Z1182,Z1182⟩,⟨Z1976,Z6126,Z1976,Z1976⟩,⟨Z2857,Z6987,Z2857,Z2857⟩⟩,⟨⟨Z515,(R (R Z4812 u76 76) u127 127),Z515,Z515⟩,⟨Z1379,(R (R Z5520 u96 96) u127 127),Z1379,Z1379⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨Z3091,Z7252,Z3091,Z3091⟩⟩,⟨⟨(R u7 Z719 7),(R Z4988 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5678,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2380 126),Z6588,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,(R Z7650 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z159,Z3754,Z159,Z159⟩,⟨Z1075,(R (R Z5168 u20 20) u84 84),Z1075,Z1075⟩,⟨Z1859,Z5990,Z1859,Z1859⟩,⟨Z2683,Z6848,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z363 71),Z4524,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5410,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6178,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u64 Z2896 64),Z7044,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z555,(R Z4840 u76 76),Z555,Z555⟩,⟨Z1400,Z5581,Z1400,Z1400⟩,⟨(R u99 Z2226 99),Z6440,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u126 Z3207 126),Z7316,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5730,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2424 u48 48),Z6660,(R Z2424 u48 48),(R Z2424 u48 48)⟩,⟨Z3495,Z7719,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3568,Z7783,(R u1 Z10 1)⟩,⟨Z895,(R (R Z5093 u20 20) u84 84),Z895,Z895⟩,⟨Z1750,Z5786,Z1750,Z1750⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6719,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩⟩,⟨⟨Z247,Z3822,Z247,Z247⟩,⟨Z1123,Z5223,Z1123,Z1123⟩,⟨Z1920,Z6048,Z1920,Z1920⟩,⟨(R u126 Z2800 126),Z6884,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1315,(R Z5441 u96 96),Z1315,Z1315⟩,⟨Z2072,Z6248,Z2072,Z2072⟩,⟨(R u121 Z2955 121),(R Z7135 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z632,(R Z4881 u76 76),Z632,Z632⟩,⟨Z1485,(R (R Z5616 u96 96) u127 127),Z1485,Z1485⟩,⟨Z2270,Z6502,Z2270,Z2270⟩,⟨Z3325,(R Z7520 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7814,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1797 99),(R Z5834 u127 127),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6760,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z298,(R Z4120 u127 127),Z298,Z298⟩,⟨(R u7 Z1149 7),Z5290,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1959,Z6092,Z1959,Z1959⟩,⟨Z2834,Z6905,Z2834,Z2834⟩⟩,⟨⟨Z486,(R Z4785 u76 76),Z486,Z486⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),Z7185,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u80 Z681 80),Z4944,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1557,(R Z5648 u96 96),Z1557,Z1557⟩,⟨Z2323,Z6552,Z2323,Z2323⟩,⟨Z3384,Z7591,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R (R Z5140 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1835,Z5956,Z1835,Z1835⟩,⟨(R u99 Z2658 99),(R Z6827 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z331 71),Z4356,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1198,(R Z5350 u96 96),Z1198,Z1198⟩,⟨(R u7 Z1987 7),Z6136,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u127 127),Z6996,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z531,(R Z4822 u76 76),Z531,Z531⟩,⟨Z1386,Z5538,Z1386,Z1386⟩,⟨Z2186,Z6404,Z2186,Z2186⟩,⟨(R (R Z3119 u116 116) u128 128),Z7261,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),Z5696,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6598,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3443,(R Z7665 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3763,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1082,(R (R Z5179 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1873,Z5998,Z1873,Z1873⟩,⟨(R Z2692 u20 20),Z6855,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4648 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z5417 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,Z6192,Z2042,Z2042⟩,⟨Z2920,Z7058,Z2920,Z2920⟩⟩,⟨⟨Z562,(R (R Z4848 u76 76) u127 127),Z562,Z562⟩,⟨Z1407,(R Z5587 u96 96),Z1407,Z1407⟩,⟨(R u99 Z2235 99),Z6450,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u64 Z3219 64),Z7358,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5067 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5748,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2428 112),Z6672,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,Z7736,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,Z7790,(R u1 Z16 1)⟩,⟨Z909,(R (R (R Z5102 u20 20) u84 84) u96 96),Z909,Z909⟩,⟨Z1755,Z5793,Z1755,Z1755⟩,⟨(R u121 Z2535 121),Z6726,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3830,Z269,Z269⟩,⟨Z1127,(R Z5234 u127 127),Z1127,Z1127⟩,⟨Z1924,Z6058,Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z453,(R (R (R Z4759 u20 20) u76 76) u84 84),Z453,Z453⟩,⟨Z1325,Z5456,Z1325,Z1325⟩,⟨Z2079,Z6262,Z2079,Z2079⟩,⟨(R u121 Z2959 121),Z7147,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z644,(R Z4901 u76 76),Z644,Z644⟩,⟨Z1497,(R Z5623 u96 96),Z1497,Z1497⟩,⟨Z2276,Z6516,Z2276,Z2276⟩,⟨Z3352,Z7527,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z7835 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R (R Z5126 u20 20) u84 84) u96 96) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5859 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2605,Z6775,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4179 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5311 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1965,Z6100,Z1965,Z1965⟩,⟨Z2847,Z6912,Z2847,Z2847⟩⟩,⟨⟨(R Z490 u76 76),(R Z4795 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1368,(R Z5508 u127 127),Z1368,Z1368⟩,⟨(R (R Z2157 u46 46) u58 58),Z6368,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3046 121),Z7211,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z689 80),Z4956,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1566,(R (R Z5652 u96 96) u127 127),Z1566,Z1566⟩,⟨Z2336,(R Z6562 u116 116),Z2336,Z2336⟩,⟨Z3390,(R Z7595 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,(R (R Z5148 u20 20) u84 84),Z1058,Z1058⟩,⟨(R Z1839 u35 35),Z5964,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2668,(R Z6837 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),Z5371,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2007 71),Z6152,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u127 127),Z7022,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4828 u76 76) u96 96),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨Z2196,Z6412,Z2196,Z2196⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7267,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5020 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1659,Z5702,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6610,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3449,Z7684,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z3780,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1104,(R (R Z5184 u20 20) u84 84),Z1104,Z1104⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨(R (R Z2743 u54 54) u61 61),Z6860,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z387,(R (R (R Z4733 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨(R u121 Z1271 121),Z5422,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2055 u48 48),Z6212,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7085,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z606,(R Z4859 u76 76),Z606,Z606⟩,⟨Z1424,(R Z5596 u96 96),Z1424,Z1424⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7372,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5071 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z5755,Z1726,Z1726⟩,⟨(R u112 Z2434 112),Z6686,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3519,(R Z7746 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,Z7803,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5112 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1759,(R Z5813 u127 127),Z1759,Z1759⟩,⟨(R u121 Z2544 121),Z6739,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u7 Z1135 7),Z5248,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6893,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z462,(R (R (R Z4764 u20 20) u76 76) u84 84),Z462,Z462⟩,⟨Z1336,Z5471,Z1336,Z1336⟩,⟨(R u57 Z2095 57),Z6280,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,(R (R Z4906 u20 20) u84 84),Z650,Z650⟩,⟨(R u126 Z1535 126),(R Z5630 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u112 Z2285 112),(R Z6526 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3359,(R Z7537 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R Z7844 u116 116),(R u1 Z41 1)⟩,⟨(R Z969 u67 67),(R (R Z5132 u20 20) u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5866,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2611,Z6796,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),Z4200,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5330,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨Z2851,Z6955,Z2851,Z2851⟩⟩,⟨⟨Z499,(R (R Z4800 u76 76) u96 96),Z499,Z499⟩,⟨Z1374,(R Z5513 u96 96),Z1374,Z1374⟩,⟨(R (R Z2162 u46 46) u58 58),Z6382,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3059 121),Z7227,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4978 u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1579,Z5663,Z1579,Z1579⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨Z3420,(R Z7625 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R (R Z5156 u20 20) u84 84) u127 127),Z1070,Z1070⟩,⟨(R u99 Z1849 99),Z5980,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2674,Z6843,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z341 7),(R Z4451 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5394,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6162 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2885,Z7031,Z2885,Z2885⟩⟩,⟨⟨Z548,(R (R Z4836 u76 76) u96 96),Z548,Z548⟩,⟨Z1394,Z5563,Z1394,Z1394⟩,⟨(R u99 Z2217 99),Z6430,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u126 Z3199 126),Z7283,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z748 71),Z5045,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5711,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2415,(R Z6622 u116 116),Z2415,Z2415⟩,⟨Z3458,Z7701,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3799,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R (R Z5189 u20 20) u84 84) u127 127),Z1108,Z1108⟩,⟨Z1897,(R Z6022 u116 116),Z1897,Z1897⟩,⟨Z2758,Z6870,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4738 u76 76) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5429,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,Z6220,Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z7114,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,(R Z4866 u76 76),Z621,Z621⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5604 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2252,Z6476,Z2252,Z2252⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7390 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5085 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1736,(R Z5760 u127 127),Z1736,Z1736⟩,⟨(R u112 Z2482 112),Z6700,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,(R Z7761 u116 116),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7772,(R u1 Z6 1)⟩,⟨Z882,(R (R Z5090 u20 20) u84 84),Z882,Z882⟩,⟨Z1744,Z5781,Z1744,Z1744⟩,⟨(R u112 Z2491 112),(R Z6712 u116 116),(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3808,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z5214,Z1116,Z1116⟩,⟨Z1903,Z6036,Z1903,Z1903⟩,⟨Z2769,(R Z6879 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4752 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u58 58),(R Z5434 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2069,Z6238,Z2069,Z2069⟩,⟨(R u121 Z2952 121),Z7132,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z628,(R (R Z4875 u76 76) u127 127),Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5613 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2264 u48 48),Z6492,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3322,Z7502,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z7811,(R u65 Z30 65)⟩,⟨Z935,(R (R (R Z5118 u20 20) u84 84) u96 96),Z935,Z935⟩,⟨Z1764,(R Z5831 u127 127),Z1764,Z1764⟩,⟨Z2556,Z6754,Z2556,Z2556⟩⟩,⟨⟨Z295,Z3875,Z295,Z295⟩,⟨(R u7 Z1145 7),Z5279,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨Z2827,(R Z6899 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z483,(R Z4774 u76 76),Z483,Z483⟩,⟨Z1341,(R Z5487 u127 127),Z1341,Z1341⟩,⟨(R u121 Z2121 121),Z6352,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7169,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4926,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,(R Z5644 u96 96),Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z6546,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,Z7578,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,Z7850,(R u65 Z63 65)⟩,⟨Z1047,(R (R (R Z5137 u20 20) u84 84) u127 127),Z1047,Z1047⟩,⟨Z1832,(R Z5871 u127 127),Z1832,Z1832⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z325 71),Z4316,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1191,(R Z5344 u96 96),Z1191,Z1191⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨Z2858,Z6988,Z2858,Z2858⟩⟩,⟨⟨Z517,(R (R Z4813 u76 76) u96 96),Z517,Z517⟩,⟨Z1381,Z5524,Z1381,Z1381⟩,⟨Z2180,(R Z6394 u116 116),Z2180,Z2180⟩,⟨(R Z3095 u58 58),Z7253,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4989 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5679 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2382 126),Z6592,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7654,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3755,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R (R Z5169 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1862,Z5992,Z1862,Z1862⟩,⟨(R Z2689 u20 20),Z6851,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4552 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5413,Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z6180,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2897,Z7048,Z2897,Z2897⟩⟩,⟨⟨Z556,(R Z4841 u76 76),Z556,Z556⟩,⟨Z1401,(R Z5583 u127 127),Z1401,Z1401⟩,⟨(R u99 Z2230 99),(R Z6442 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3208 126),Z7322,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R Z5061 u20 20) u84 84),(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5731 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2425 u48 48),Z6664,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3569,(R Z7785 u116 116),(R u1 Z12 1)⟩,⟨Z899,(R (R Z5094 u20 20) u84 84),Z899,Z899⟩,⟨Z1751,(R Z5787 u127 127),Z1751,Z1751⟩,⟨(R (R u112 Z2501 112) u128 128),Z6720,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨Z259,Z3823,Z259,Z259⟩,⟨Z1124,Z5224,Z1124,Z1124⟩,⟨Z1921,Z6052,Z1921,Z1921⟩,⟨(R u126 Z2803 126),Z6885,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,(R (R (R Z4756 u20 20) u76 76) u84 84),Z436,Z436⟩,⟨Z1316,(R (R Z5442 u96 96) u127 127),Z1316,Z1316⟩,⟨(R u112 Z2073 112),Z6252,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2956 121),Z7141,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z635,(R (R Z4882 u76 76) u127 127),Z635,Z635⟩,⟨Z1487,(R Z5617 u96 96),Z1487,Z1487⟩,⟨Z2271,Z6504,Z2271,Z2271⟩,⟨Z3326,Z7523,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3641,(R Z7815 u116 116),(R (R u65 Z34 65) u67 67)⟩,⟨Z943,(R (R (R Z5123 u20 20) u84 84) u96 96),Z943,Z943⟩,⟨(R u99 Z1799 99),(R Z5836 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6762 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4131 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5291 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1960,(R Z6094 u116 116),Z1960,Z1960⟩,⟨Z2836,Z6906,Z2836,Z2836⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4786 u76 76) u96 96),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1358,Z5504,Z1358,Z1358⟩,⟨Z2131,Z6360,Z2131,Z2131⟩,⟨(R u57 Z3032 57),Z7203,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 Z682 80),Z4950,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1560,(R (R Z5649 u96 96) u127 127),Z1560,Z1560⟩,⟨Z2330,Z6554,Z2330,Z2330⟩,⟨Z3385,Z7592,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1053,(R (R Z5142 u20 20) u84 84),Z1053,Z1053⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨(R u99 Z2659 99),Z6828,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z332 71),Z4359,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),(R (R Z5351 u96 96) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2873 u127 127),Z6997,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z535,(R (R Z4825 u76 76) u127 127),Z535,Z535⟩,⟨Z1387,Z5539,Z1387,Z1387⟩,⟨Z2187,Z6406,Z2187,Z2187⟩,⟨(R Z3120 u128 128),Z7262,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5013,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1611,Z5698,Z1611,Z1611⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6600,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3445,(R Z7680 u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3775,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1088,(R (R Z5180 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1876,Z6000,Z1876,Z1876⟩,⟨Z2719,Z6857,Z2719,Z2719⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u121 Z1265 121),(R Z5418 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2052 u48 48),Z6194,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z2925 u116 116) u128 128),Z7064,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z566,(R Z4853 u76 76),Z566,Z566⟩,⟨Z1410,(R Z5588 u96 96),Z1410,Z1410⟩,⟨Z2238,Z6452,Z2238,Z2238⟩,⟨(R u64 Z3220 64),Z7366,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5068 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5749 u127 127),Z1712,Z1712⟩,⟨(R u112 Z2429 112),Z6676,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,Z7737,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R Z7792 u116 116),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5103 u20 20) u84 84),Z910,Z910⟩,⟨Z1756,(R Z5795 u127 127),Z1756,Z1756⟩,⟨(R u121 Z2538 121),Z6727,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z270,Z3835,Z270,Z270⟩,⟨Z1128,(R Z5244 u96 96),Z1128,Z1128⟩,⟨Z1925,Z6060,Z1925,Z1925⟩,⟨(R u126 Z2812 126),Z6890,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z456,(R (R (R Z4760 u20 20) u76 76) u84 84),Z456,Z456⟩,⟨Z1326,Z5459,Z1326,Z1326⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨(R u121 Z2960 121),Z7148,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z646,(R (R Z4902 u76 76) u127 127),Z646,Z646⟩,⟨Z1498,(R (R Z5624 u96 96) u127 127),Z1498,Z1498⟩,⟨(R u112 Z2279 112),Z6518,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3353,(R Z7529 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,Z7837,(R u1 Z38 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5127 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5861 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2607 u116 116),(R Z6777 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5312 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1966,Z6102,Z1966,Z1966⟩,⟨Z2848,Z6913,Z2848,Z2848⟩⟩,⟨⟨Z491,(R Z4797 u76 76),Z491,Z491⟩,⟨Z1369,(R Z5509 u96 96),Z1369,Z1369⟩,⟨(R (R Z2159 u46 46) u58 58),Z6370,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3047 121),Z7217,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4966 u96 96),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1569,Z5659,Z1569,Z1569⟩,⟨Z2339,Z6566,Z2339,Z2339⟩,⟨Z3412,Z7596,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1060,(R (R Z5151 u20 20) u84 84),Z1060,Z1060⟩,⟨(R u99 Z1845 99),Z5968,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2669,Z6838,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z337 7),Z4408,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,Z5374,Z1212,Z1212⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6154,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2877 u127 127),Z7026,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4829 u76 76) u96 96),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1391,Z5551,Z1391,Z1391⟩,⟨(R Z2210 u35 35),Z6416,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7268,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z5033,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5704 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6614,Z2401,Z2401⟩,⟨Z3451,(R Z7687 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z3782,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1105,(R (R Z5185 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1893,Z6014,Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6861 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4735 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),Z5423,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2056 u48 48),Z6214,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7097,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z609,(R Z4862 u76 76),Z609,Z609⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5597 u96 96) u127 127),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2246,Z6464,Z2246,Z2246⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z7375 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,Z5757,Z1729,Z1729⟩,⟨Z2438,Z6688,Z2438,Z2438⟩,⟨Z3521,Z7755,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R Z7806 u116 116),(R u65 Z22 65)⟩,⟨(R Z914 u84 84),(R (R Z5113 u20 20) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1760,Z5814,Z1760,Z1760⟩,⟨(R u121 Z2547 121),Z6740,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,Z3859,Z291,Z291⟩,⟨(R u7 Z1137 7),Z5260,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6070,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6895,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z464,(R (R (R Z4765 u20 20) u76 76) u84 84),Z464,Z464⟩,⟨Z1337,(R Z5480 u127 127),Z1337,Z1337⟩,⟨(R u121 Z2112 121),Z6284,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z7163,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z651,(R (R Z4907 u20 20) u84 84),Z651,Z651⟩,⟨(R u126 Z1536 126),(R (R Z5631 u96 96) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2292 u76 76),Z6532,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3372,Z7553,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7845,(R u1 Z42 1)⟩,⟨Z1023,(R (R Z5133 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1818,(R Z5867 u127 127),Z1818,Z1818⟩,⟨(R Z2612 u116 116),(R Z6804 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4204 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5338,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨Z2852,(R Z6957 u116 116),Z2852,Z2852⟩⟩,⟨⟨Z503,(R Z4801 u76 76),Z503,Z503⟩,⟨Z1375,(R Z5517 u96 96),Z1375,Z1375⟩,⟨Z2164,Z6384,Z2164,Z2164⟩,⟨(R u121 Z3060 121),Z7232,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z703,(R Z4979 u96 96),Z703,Z703⟩,⟨Z1590,Z5670,Z1590,Z1590⟩,⟨Z2346,Z6580,Z2346,Z2346⟩,⟨Z3422,(R Z7641 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,(R (R Z5159 u20 20) u84 84),Z1072,Z1072⟩,⟨(R u99 Z1851 99),Z5984,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2677,Z6844,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z344 7),(R Z4464 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1231 u84 84),Z5395,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6164 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u64 Z2887 64),(R Z7032 u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨Z549,(R (R (R Z4837 u76 76) u96 96) u127 127),Z549,Z549⟩,⟨Z1395,(R Z5565 u127 127),Z1395,Z1395⟩,⟨(R u99 Z2220 99),Z6432,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u126 Z3204 126),(R Z7285 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5055 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5715,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2417,Z6626,Z2417,Z2417⟩,⟨Z3488,(R Z7703 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3800,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5190 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1898,(R Z6024 u116 116),Z1898,Z1898⟩,⟨Z2761,(R Z6872 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z418 65),(R Z4747 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5430 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2061 112),Z6224,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7124,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z623,(R (R Z4867 u76 76) u127 127),Z623,Z623⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5606 u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2256,Z6480,Z2256,Z2256⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7392,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5086 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,Z5765,Z1738,Z1738⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6702 u116 116),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3534,Z7762,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,(R Z7774 u116 116),(R u1 Z7 1)⟩,⟨(R Z885 u20 20),(R (R Z5091 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z5784,Z1746,Z1746⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6713,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3809,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨Z1905,Z6038,Z1905,Z1905⟩,⟨Z2770,(R Z6881 u116 116),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5435 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2070 112),Z6240,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2953 121),Z7133,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z629,(R Z4879 u76 76),Z629,Z629⟩,⟨Z1475,(R Z5614 u96 96),Z1475,Z1475⟩,⟨(R Z2268 u48 48),Z6494,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3323,(R Z7510 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7812,(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5119 u20 20) u84 84) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1794 99),Z5832,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2560,Z6755,Z2560,Z2560⟩⟩,⟨⟨Z296,Z3881,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5283,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1955,Z6086,Z1955,Z1955⟩,⟨Z2828,Z6900,Z2828,Z2828⟩⟩,⟨⟨Z484,(R Z4782 u76 76),Z484,Z484⟩,⟨Z1347,Z5497,Z1347,Z1347⟩,⟨(R u121 Z2123 121),Z6354,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,Z7179,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z679 80),Z4937,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1554,(R (R Z5646 u96 96) u127 127),Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),Z6548,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,Z7588,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R Z7851 u116 116),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5138 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1833,(R Z5872 u127 127),Z1833,Z1833⟩,⟨(R u99 Z2655 99),Z6821,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z326 71),Z4328,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1196,(R Z5348 u96 96),Z1196,Z1196⟩,⟨(R u7 Z1981 7),Z6130,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2863,(R Z6990 u116 116),Z2863,Z2863⟩⟩,⟨⟨Z518,(R Z4816 u76 76),Z518,Z518⟩,⟨Z1384,(R Z5531 u127 127),Z1384,Z1384⟩,⟨Z2183,Z6398,Z2183,Z2183⟩,⟨Z3107,Z7254,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u96 96) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5685,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2384 126),(R Z6594 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7656,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z1077,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1077,Z1077⟩,⟨(R Z1870 u116 116),Z5994,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2690 u20 20),Z6852,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4636,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1239 57),(R Z5414 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2030,Z6184,Z2030,Z2030⟩,⟨(R u64 Z2898 64),Z7049,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z560,(R Z4846 u76 76),Z560,Z560⟩,⟨Z1404,(R Z5585 u127 127),Z1404,Z1404⟩,⟨(R u99 Z2232 99),(R Z6444 u116 116),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3209 126),Z7349,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z811,(R (R Z5063 u20 20) u84 84),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5741,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2426 u48 48),(R Z6666 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3500,(R Z7725 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3570,Z7787,(R u1 Z13 1)⟩,⟨Z907,(R (R Z5100 u20 20) u84 84),Z907,Z907⟩,⟨Z1753,(R Z5788 u127 127),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6723,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z267,Z3824,Z267,Z267⟩,⟨Z1125,Z5227,Z1125,Z1125⟩,⟨Z1922,Z6054,Z1922,Z1922⟩,⟨(R u126 Z2806 126),Z6887,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,(R (R (R Z4757 u20 20) u76 76) u84 84),Z440,Z440⟩,⟨Z1317,Z5443,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z6254,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z2957 121),Z7144,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z637,(R Z4899 u76 76),Z637,Z637⟩,⟨Z1495,(R Z5621 u96 96),Z1495,Z1495⟩,⟨(R u112 Z2273 112),Z6512,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3328,Z7525,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7817 u116 116),Z35⟩,⟨Z958,(R (R (R Z5124 u20 20) u84 84) u96 96),Z958,Z958⟩,⟨(R u99 Z1805 99),(R Z5837 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6771,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4136 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5308,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1962,(R Z6096 u116 116),Z1962,Z1962⟩,⟨Z2837,Z6909,Z2837,Z2837⟩⟩,⟨⟨(R Z488 u76 76),(R Z4787 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1361,(R Z5505 u127 127),Z1361,Z1361⟩,⟨Z2136,Z6362,Z2136,Z2136⟩,⟨(R u57 Z3033 57),Z7204,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z683,(R Z4951 u127 127),Z683,Z683⟩,⟨Z1563,(R Z5650 u96 96),Z1563,Z1563⟩,⟨Z2332,Z6558,Z2332,Z2332⟩,⟨Z3386,Z7593,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1054,(R (R Z5146 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1837,Z5960,Z1837,Z1837⟩,⟨(R Z2661 u116 116),Z6830,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4372 u96 96),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1205 u20 20),Z5361,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1993 7),Z6148,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,(R Z6999 u116 116),Z2874,Z2874⟩⟩,⟨⟨Z538,(R (R Z4826 u76 76) u96 96),Z538,Z538⟩,⟨Z1388,Z5543,Z1388,Z1388⟩,⟨Z2188,Z6408,Z2188,Z2188⟩,⟨(R (R Z3123 u116 116) u128 128),Z7264,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5017,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u64 Z1615 64),Z5699,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u126 Z2391 126),Z6606,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7682,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z3776,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5181 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1879,Z6008,Z1879,Z1879⟩,⟨Z2735,Z6858,Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4725 u127 127),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 Z1268 121),Z5419,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,Z6200,Z2053,Z2053⟩,⟨(R (R Z2926 u116 116) u128 128),Z7083,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4856 u76 76),Z599,Z599⟩,⟨Z1413,(R Z5589 u96 96),Z1413,Z1413⟩,⟨Z2242,Z6454,Z2242,Z2242⟩,⟨(R u64 Z3221 64),Z7367,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5069 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5751 u127 127),Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z6680,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3506,(R Z7739 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7793,(R u1 Z18 1)⟩,⟨(R Z911 u84 84),(R (R Z5107 u20 20) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1757,Z5805,Z1757,Z1757⟩,⟨(R u121 Z2541 121),Z6731,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨Z1129,(R Z5245 u96 96),Z1129,Z1129⟩,⟨Z1928,Z6062,Z1928,Z1928⟩,⟨(R u126 Z2813 126),Z6891,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z459,(R (R (R Z4762 u20 20) u76 76) u84 84),Z459,Z459⟩,⟨Z1328,(R Z5463 u127 127),Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7150 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,(R (R Z4903 u76 76) u127 127),Z647,Z647⟩,⟨Z1499,(R Z5628 u96 96),Z1499,Z1499⟩,⟨(R u112 Z2280 112),Z6520,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3355,Z7530,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3666,(R Z7838 u116 116),(R u1 Z39 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z5128 u20 20) u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5862 u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2608 u116 116),Z6794,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4188 u20 20) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5317,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,Z6104,Z1969,Z1969⟩,⟨Z2849,Z6928,Z2849,Z2849⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4798 u76 76) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1372,(R Z5510 u96 96),Z1372,Z1372⟩,⟨(R Z2160 u58 58),Z6378,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),Z7223,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z691 80),Z4969,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1577,Z5660,Z1577,Z1577⟩,⟨Z2342,Z6568,Z2342,Z2342⟩,⟨Z3413,Z7607,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3732,Z87,Z87⟩,⟨Z1064,(R (R Z5152 u20 20) u84 84),Z1064,Z1064⟩,⟨(R u99 Z1846 99),Z5974,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2671,Z6839,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4409,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1224,Z5380,Z1224,Z1224⟩,⟨(R u71 Z2012 71),Z6158,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2878,Z7027,Z2878,Z2878⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4830 u76 76) u96 96),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1392,(R Z5558 u127 127),Z1392,Z1392⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨(R u126 Z3197 126),(R Z7270 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z745 71),Z5034,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),(R Z5706 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2412,Z6618,Z2412,Z2412⟩,⟨Z3454,Z7691,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z3783,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1106,(R (R (R Z5186 u20 20) u84 84) u127 127),Z1106,Z1106⟩,⟨Z1894,Z6016,Z1894,Z1894⟩,⟨Z2755,Z6862,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z392 1),(R Z4736 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),Z5427,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,Z6216,Z2057,Z2057⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,(R Z4864 u76 76),Z615,Z615⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5599 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7384,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5073 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5758,Z1734,Z1734⟩,⟨Z2440,Z6692,Z2440,Z2440⟩,⟨Z3522,Z7759,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,Z7808,(R u65 Z23 65)⟩,⟨Z915,(R (R (R Z5114 u20 20) u84 84) u127 127),Z915,Z915⟩,⟨Z1761,(R Z5815 u127 127),Z1761,Z1761⟩,⟨(R u121 Z2548 121),Z6743,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1951,Z6078,Z1951,Z1951⟩,⟨Z2821,Z6896,Z2821,Z2821⟩⟩,⟨⟨Z472,(R (R (R Z4766 u20 20) u76 76) u84 84),Z472,Z472⟩,⟨Z1338,Z5483,Z1338,Z1338⟩,⟨(R u121 Z2115 121),(R Z6288 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7165 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z652,(R (R (R Z4908 u20 20) u84 84) u96 96),Z652,Z652⟩,⟨(R u126 Z1544 126),(R Z5640 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨Z3373,Z7557,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7846 u116 116),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5134 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1829,(R Z5868 u127 127),Z1829,Z1829⟩,⟨Z2613,Z6808,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R Z4311 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z5339 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1974,Z6120,Z1974,Z1974⟩,⟨Z2854,Z6961,Z2854,Z2854⟩⟩,⟨⟨Z512,(R Z4803 u76 76),Z512,Z512⟩,⟨Z1376,(R Z5518 u96 96),Z1376,Z1376⟩,⟨Z2166,Z6386,Z2166,Z2166⟩,⟨Z3071,(R Z7246 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z705,(R Z4981 u96 96),Z705,Z705⟩,⟨Z1591,(R Z5671 u127 127),Z1591,Z1591⟩,⟨Z2347,Z6584,Z2347,Z2347⟩,⟨Z3424,Z7646,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨Z1073,(R (R Z5163 u20 20) u84 84),Z1073,Z1073⟩,⟨(R u99 Z1853 99),Z5986,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2678,Z6845,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4468 u96 96) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u96 96),(R Z5396 u127 127),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u71 Z2019 71),Z6168,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7033,Z2888,Z2888⟩⟩,⟨⟨Z550,(R Z4838 u76 76),Z550,Z550⟩,⟨Z1397,Z5577,Z1397,Z1397⟩,⟨(R u99 Z2223 99),Z6434,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u126 Z3205 126),(R Z7288 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5056 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z5716 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,Z6628,Z2418,Z2418⟩,⟨Z3489,Z7704,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1110,(R (R (R Z5191 u20 20) u84 84) u127 127),Z1110,Z1110⟩,⟨Z1899,Z6028,Z1899,Z1899⟩,⟨Z2764,Z6874,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z421 65),(R Z4749 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z5431 u96 96),Z1288,Z1288⟩,⟨(R u112 Z2064 112),(R Z6226 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2949 121),(R Z7126 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z624,(R Z4870 u76 76),Z624,Z624⟩,⟨Z1447,(R (R Z5607 u96 96) u127 127),Z1447,Z1447⟩,⟨Z2257,Z6484,Z2257,Z2257⟩,⟨Z3318,(R Z7393 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1740,Z5766,Z1740,Z1740⟩,⟨(R u112 Z2485 112),(R Z6704 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3545,(R Z7764 u116 116),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39224 ok39224)
