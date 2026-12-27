import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s32064 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473751) (lf 90117) (lf 90117)) (node (lf 127005338443943) (lf 1134992876326060056) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 891817741525762098) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 7969840197942238478356) (lf 1925227) (lf 1925227))) (node (node (lf 92368171745412) (lf 107214866432016) (lf 92368171745412) (lf 92368171745412)) (node (lf 59926403964941) (lf 819747495453573160) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056162730178) (lf 6936642379230459625480) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147447) (lf 972880879511109668) (lf 8121147447) (lf 8121147447))) (node (node (lf 1677893651) (lf 981884785264377910) (lf 1677893651) (lf 1677893651)) (node (lf 3825623077) (lf 1116988373153480750) (lf 3825623077) (lf 3825623077)) (node (lf 5973401625) (lf 8560172030501967134728) (lf 5973401625) (lf 5973401625)) (node (lf 1007735) (lf 7305739413381651562546) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736280076) (lf 837755296490422288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 94905178124558541550665754) (lf 882810539720867852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 8560117989505461846028) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 7969939299124273365052) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3260771) (lf 1597575) (lf 1597575)) (node (lf 2751782921) (lf 95665028186136) (lf 2751782921) (lf 2751782921)) (node (lf 7047159877) (lf 891820484734795844) (lf 7047159877) (lf 7047159877)) (node (lf 68727060930667) (lf 8117513229723985657876) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624270987) (lf 107214597963800) (lf 13624270987) (lf 13624270987)) (node (lf 129753983303820) (lf 1116985074618597416) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133264076869) (lf 945830694041714696) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445145505848) (lf 1062958370958917668) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 7516717091) (lf 1237015) (lf 1237015)) (node (lf 303125) (lf 7516831808) (lf 303125) (lf 303125)) (node (lf 138003407855819) (lf 8560280116893024223240) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067521) (lf 8707773027779420438578) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730829) (lf 783720896249823248) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 860288693830090772) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925315) (lf 8707836057283482812428) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 8117513256112264724548) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 101166412513416) (lf 1117010363385823256) (lf 101166412513416) (lf 101166412513416)) (node (lf 1663173) (lf 945866978798223434) (lf 1663173) (lf 1663173)) (node (lf 1957999) (lf 801734195516096548) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 954870333855924252) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362461229) (lf 981879282807078956) (lf 4362461229) (lf 4362461229)) (node (lf 121510599237781) (lf 8560054936911655288840) (lf 121510599237781) (lf 121510599237781)) (node (lf 8389615675) (lf 7231952430489609371686) (lf 8389615675) (lf 8389615675))) (node (node (lf 48932092846101) (lf 963886881576763476) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651826838) (lf 9150548947436481200212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716380) (lf 828739301008506892) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 981880382318559248) (lf 1319055) (lf 1319055)) (node (lf 103916399599773) (lf 105015708942372) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 6567788569145960087572) (lf 15906709733) (lf 15906709733)) (node (lf 3227973) (lf 8117540285406610391122) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 129205167038635) (lf 837755296893321244) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970471896088716) (lf 5460866824533992112136) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880243) (lf 990889780730806308) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 94565516730412) (lf 1204243) (lf 1204243)) (node (lf 7583834153) (lf 9298276000423524368428) (lf 7583834153) (lf 7583834153)) (node (lf 119311441748119) (lf 8117396129536604045320) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389369917) (lf 7453313361573549899818) (lf 8389369917) (lf 8389369917))) (node (node (lf 14698127515) (lf 92361661284368) (lf 14698127515) (lf 14698127515)) (node (lf 3825541145) (lf 909801897895477256) (lf 3825541145) (lf 3825541145)) (node (lf 1810589) (lf 7305676342096147333132) (lf 1810589) (lf 1810589)) (node (lf 3490073) (lf 8560262128882793775160) (lf 3490073) (lf 3490073))) (node (node (lf 303139) (lf 136347495432208) (lf 303139) (lf 303139)) (node (lf 4362575929) (lf 129755190755364) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 7969795161945964691476) (lf 16577781927) (lf 16577781927)) (lf 3260747)))) (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 92363272028184) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181895) (lf 990889780932476978) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 7305793440084505690132) (lf 7181262891) (lf 7181262891))) (node (node (lf 1006739467) (lf 13086867472) (lf 1006739467) (lf 1006739467)) (node (lf 4094009357) (lf 837761897184313384) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056095482002) (lf 7969660047360073564168) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 891820483057057828) (lf 16712130775) (lf 16712130775))) (node (node (lf 1677893637) (lf 1135014320695902262) (lf 1677893637) (lf 1677893637)) (node (lf 499763) (lf 1116992771199598646) (lf 499763) (lf 499763)) (node (lf 66526426865689) (lf 7969885227341442498568) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105591) (lf 7231970451485188653106) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 1134992876326060048) (lf 103914386186389) (lf 103914386186389)) (node (lf 103916399648923) (lf 945832893937762316) (lf 103916399648923) (lf 103916399648923)) (node (lf 876611) (lf 7969840193544191967244) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 8707836083671761879100) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 7046766629) (lf 100063074762776) (lf 7046766629) (lf 7046766629)) (node (lf 1477237858288320520) (lf 945863680263340100) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 13429734148749317144620) (lf 8707836061681529323540) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7453250302387237781643) (lf 116561319460888) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 9150368781461153497132) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1062924286098178056) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956185305) (lf 1044946171204288548) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3691175943) (lf 136352529055808) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855638) (lf 116555749425216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241098) (lf 6272559594774731063308) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249050873) (lf 8560280139982768406578) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939724) (lf 94563234840592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4094124061) (lf 909808494965243924) (lf 4094124061) (lf 4094124061)) (node (lf 8929278100447367282850) (lf 765693303332306964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 8707836088069808390212) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 1044936279962468488) (lf 1135043453861691416) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832722117) (lf 1044946177043005514) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 891806189405683748) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 819747502097350696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154452497) (lf 954857684640317484) (lf 3154452497) (lf 3154452497)) (node (lf 8117540287063797563540) (lf 7231925392399170682888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980599003) (lf 7231970444888118886438) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054144109948558278664) (lf 981902379597906006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3825655849) (lf 1135023662652325972) (lf 3825655849) (lf 3825655849)) (node (lf 1810651) (lf 909804095509135372) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 7969885253729721565240) (lf 3195149) (lf 3195149))) (node (node (lf 1564827) (lf 100059853537296) (lf 1564827) (lf 1564827)) (node (lf 103916332482716) (lf 107758515421220) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892455) (lf 7453232284685629177876) (lf 1892455) (lf 1892455)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 85769423683612) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1728595) (lf 6789032397843495747592) (lf 1728595) (lf 1728595)) (node (lf 1126035163082014898) (lf 882806686598234148) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5570453523) (lf 95668450885678) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 837765192497971246) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 7305757404690416893960) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067049149) (lf 7305793452179133595690) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14698111115) (lf 102258473893904) (lf 14698111115) (lf 14698111115)) (node (lf 66524816023593) (lf 860268902083624972) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053717661) (lf 6936777489418304241676) (lf 139103053717661) (lf 139103053717661)) (node (lf 3440925) (lf 7305793462074738245692) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 981901273039798288) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 1062940778773078054) (lf 581699) (lf 581699)) (node (lf 8121032807) (lf 6936804515414115024916) (lf 8121032807) (lf 8121032807)) (lf 3440975)))) (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 783720896249823256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 909828286174543928) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 8560172037099036901396) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 119859854393360) (lf 2885902347) (lf 2885902347)) (node (lf 59926403915789) (lf 981877083783823400) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973385299) (lf 747672307484622856) (lf 5973385299) (lf 5973385299)) (node (lf 16577781975) (lf 990899676335603748) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 107214866874426) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094107685) (lf 1116992771199991862) (lf 4094107685) (lf 4094107685)) (node (lf 16711885015) (lf 8117477194329896861704) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 7969876243231931924530) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 837761893560287248) (lf 88521223348365) (lf 88521223348365)) (node (lf 138001260109995) (lf 1044912086343999500) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990885) (lf 7969876222341210996748) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 7453376426261984362564) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3260781) (lf 872488965) (lf 872488965)) (node (lf 3825541129) (lf 116553870213144) (lf 3825541129) (lf 3825541129)) (node (lf 50033081278475) (lf 1044942878508122180) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 846767993437601828) (lf 16980484331) (lf 16980484331))) (node (node (lf 9887580933094851559428) (lf 13087146008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 819749697698054188) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820693) (lf 7453232278088559411208) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315186392) (lf 1062964968028782628) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282159239) (lf 116559171977294) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 1135024762163740736) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020317460381850) (lf 7231790286609372577804) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 7969840217733447778360) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 94565516541968) (lf 270359) (lf 270359)) (node (lf 4362575901) (lf 1044940126843371540) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 882786895388770324) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 8117513257211776352326) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882786900221427845) (lf 3424633) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 90067113590792198824411146) (lf 6862963500321660567580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941701) (lf 990907373118521426) (lf 1941701) (lf 1941701)) (node (lf 8657969261) (lf 1062942977795899428) (lf 8657969261) (lf 8657969261))) (node (node (lf 11745222795) (lf 819749701120606252) (lf 11745222795) (lf 11745222795)) (node (lf 7583686673) (lf 954857686519414828) (lf 7583686673) (lf 7583686673)) (node (lf 990910679573102740) (lf 8560090965708674318344) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16846250203) (lf 7969876236634862157862) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252200188107194376) (lf 1135024766928781398) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558553) (lf 1135026961187209306) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733455517) (lf 1044912086343516172) (lf 121510733455517) (lf 121510733455517)) (node (lf 3375377) (lf 7748542339243313807416) (lf 3375377) (lf 3375377))) (node (node (lf 855771900466610318) (lf 1135007169977434128) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 138551150084252) (lf 111057050353700) (lf 138551150084252) (lf 138551150084252)) (node (lf 6912794663) (lf 6789167512429386874900) (lf 6912794663) (lf 6912794663)) (lf 3375433))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (node (lf 1417261) (lf 1134992876326748188) (lf 1417261) (lf 1417261)) (node (lf 102158438020455122562727954) (lf 7969624018563054534664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389599317) (lf 972878680487821348) (lf 8389599317) (lf 8389599317))) (node (node (lf 14161191059) (lf 981880387217866798) (lf 14161191059) (lf 14161191059)) (node (lf 133603213631667) (lf 963865983540789294) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108004270019068054) (lf 8117414143935113560072) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1153060609606910172) (lf 8560181056392919564330) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237069837) (lf 117653515730960) (lf 51129237069837) (lf 51129237069837)) (node (lf 12416630952) (lf 747674510333100044) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 8707664920497642422284) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 8707746011679214305340) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 117655261069328) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 909820589593149482) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 7969822183543728963604) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162451)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 94565516541976) (lf 2751782949) (lf 2751782949)) (node (lf 4765294601) (lf 909832140706365500) (lf 4765294601) (lf 4765294601)) (node (lf 16846250155) (lf 8560181044298291658772) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 138551552344080) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125901) (lf 92366493564968) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995624981) (lf 846751500763168776) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147497) (lf 945864778902454308) (lf 8121147497) (lf 8121147497))) (node (node (lf 116558702747794) (lf 116561319460928) (lf 116558702747794) (lf 116558702747794)) (node (lf 466965) (lf 8043735281518988918842) (lf 466965) (lf 466965)) (node (lf 51133398278219) (lf 8117513223126915891208) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 7969885250431186681906) (lf 1958079) (lf 1958079))) (node (node (lf 121508719763613) (lf 981877083783626768) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150619963546) (lf 81370236092436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990887) (lf 8560181039900245147660) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8560181070686570725444) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3375473) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 963886874261880856) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519691862294538) (lf 909835982755938374) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104127590573) (lf 972868784883023908) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887652997286160605188) (lf 819744752848519196) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 9297996777246626889772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 6789167505832317108232) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302006923448) (lf 1044956066809085988) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 48929945346069) (lf 119859854393422) (lf 48929945346069) (lf 48929945346069)) (node (lf 135801968418983) (lf 1135043453861691456) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 8707529812508821061644) (lf 68725718605853) (lf 68725718605853)) (node (lf 3252619) (lf 7453367412465659838520) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 837765192095219728) (lf 188431) (lf 188431)) (node (lf 68723839311901) (lf 91265840758820) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693605) (lf 972858889278357524) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 8707836089169320017990) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 102816082665643) (lf 9297933718055750565916) (lf 102816082665643) (lf 102816082665643)) (node (lf 1941645) (lf 1044956072647655516) (lf 1941645) (lf 1941645)) (node (lf 942163) (lf 891810587452260388) (lf 942163) (lf 942163))) (node (node (lf 1140973577) (lf 954857689941966892) (lf 1140973577) (lf 1140973577)) (node (lf 4362444817) (lf 9150548925446248644652) (lf 4362444817) (lf 4362444817)) (node (lf 103367511432038939215052822) (lf 7305739390291907379208) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 8117477210822571278374) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 136352529055856) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136281) (lf 860288693024784392) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810645) (lf 7453232280287582666764) (lf 1810645) (lf 1810645)) (node (lf 3375385) (lf 7969939296925250109496) (lf 3375385) (lf 3375385))) (node (node (lf 2214797329) (lf 5235015696) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 118753631862820) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 6936777493816350752788) (lf 15638257831) (lf 15638257831)) (lf 3539273))) (node (node (node (lf 79790579942186610048679940) (lf 94568939094032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 9150359772062875484200) (lf 7315234859) (lf 7315234859)) (node (lf 133605361361107) (lf 666607514057605128) (lf 133605361361107) (lf 133605361361107)) (node (lf 1024085) (lf 882808885621522468) (lf 1024085) (lf 1024085))) (node (node (lf 14161240211) (lf 100066497511478) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376620322978) (lf 1135002771931004974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5973401685) (lf 7453367386077380771848) (lf 5973401685) (lf 5973401685)) (node (lf 1139548160517701820) (lf 8707836073776157229098) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51131384569877) (lf 138546786795536) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 801717705861644300) (lf 1531963) (lf 1531963)) (node (lf 2105561) (lf 7453313345080875483148) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 8707755018878469062716) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 1135043453861691408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11953940565910645915652) (lf 1062942977796333610) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1117020816129425576) (lf 7231970434992514236436) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342675))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 774711497837576216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 909832140035276850) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 8117414150532183326740) (lf 8255283307) (lf 8255283307))) (node (node (lf 11275411590) (lf 10939269136) (lf 11275411590) (lf 11275411590)) (node (lf 4094009381) (lf 9150404808059149271080) (lf 4094009381) (lf 4094009381)) (node (lf 8043744303020015894674) (lf 7231790284410349322248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 990895278289027108) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 981891933365026870) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825623061) (lf 1135002771931398190) (lf 3825623061) (lf 3825623061)) (node (lf 66526426882073) (lf 8707745983091911983112) (lf 66526426882073) (lf 66526426882073)) (node (lf 974959) (lf 7969822200036403380274) (lf 974959) (lf 974959))) (node (node (lf 85837127663780156267462668) (lf 85766202163216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558541550600218) (lf 882782499154460684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 827459) (lf 8707691942095406694412) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 8560235109484052758588) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 7046766631) (lf 1116988373152940056) (lf 7046766631) (lf 7046766631)) (node (lf 5973254153) (lf 909834881834975295) (lf 5973254153) (lf 5973254153)) (node (lf 68727060930661) (lf 8560235087493820203028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476885643) (lf 107214866432024) (lf 11476885643) (lf 11476885643)) (node (lf 1062952877763674252) (lf 1134999473396514856) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6241853525) (lf 972852292208590856) (lf 6241853525) (lf 6241853525)) (node (lf 136905775456473) (lf 945866977925742628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691192343) (lf 10939662400) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 138546787237952) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8707854069482969071624) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 8117540267814424346674) (lf 8658034801) (lf 8658034801))) (node (node (lf 6936696433977169445004) (lf 819749693805658128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 882810540257738772) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925283) (lf 8707854071681992327180) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 8560235113882099269700) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 127555698237606) (lf 1135024762163740696) (lf 127555698237606) (lf 127555698237606)) (node (lf 1810635) (lf 972888576562495562) (lf 1810635) (lf 1810635)) (node (lf 7584211023) (lf 828755793682972708) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246853) (lf 963877533110681628) (lf 10537246853) (lf 10537246853)) (node (lf 3154485265) (lf 94565516705836) (lf 3154485265) (lf 3154485265)) (node (lf 119311307415701) (lf 8707628889501600137224) (lf 119311307415701) (lf 119311307415701)) (node (lf 8255135803) (lf 7453313359374526644262) (lf 8255135803) (lf 8255135803))) (node (node (lf 48930482233353) (lf 981901280086278228) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 9298122900026426048596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 846753699786424332) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3211529) (lf 8707746009480191049784) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 95665028186128) (lf 1564833) (lf 1564833)) (node (lf 139100906021037) (lf 101161445556260) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241477) (lf 6789149498030877360148) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 8560280157574954451026) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 837755300114546716) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339946054) (lf 630578717038575624) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315731) (lf 1044932977064558628) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 107213927350316) (lf 3422724115) (lf 3422724115)) (node (lf 7583637521) (lf 819750793988456494) (lf 7583637521) (lf 7583637521)) (node (lf 135804250415303) (lf 8560117987306438590472) (lf 135804250415303) (lf 135804250415303)) (node (lf 68726792364093) (lf 7969822195638356869162) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 94560952975376) (lf 12550627475) (lf 12550627475)) (node (lf 8120639529) (lf 990866691188293640) (lf 8120639529) (lf 8120639529)) (node (lf 16980353181) (lf 8560054939110678544396) (lf 16980353181) (lf 16980353181)) (node (lf 3522841) (lf 8707836081472738623544) (lf 3522841) (lf 3522841))) (node (node (lf 319523) (lf 138546787123216) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 129749620613156) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 8117369114535909539860) (lf 15503777959) (lf 15503777959)) (lf 3293515)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 127005875298439) (lf 954855485616750616) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217821735768159698950) (lf 1044940128856637490) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 7748515297854340235284) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 116561319460880) (lf 1812045835) (lf 1812045835)) (node (lf 7315365933) (lf 92364211748904) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 8117233999950018412552) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 909834881834975268) (lf 16712130743) (lf 16712130743))) (node (node (lf 5704458261) (lf 107214866481210) (lf 5704458261) (lf 5704458261)) (node (lf 3422855189) (lf 1135007169977516086) (lf 3422855189) (lf 3422855189)) (node (lf 8120901657) (lf 8117459179931387346952) (lf 8120901657) (lf 8120901657)) (node (lf 2105583) (lf 7969840214434912895026) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 774711497837576208) (lf 121506572230805) (lf 121506572230805)) (node (lf 138001394393267) (lf 972854491702034444) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 8560136003903971360780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 8560280145480326545468) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3342697) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1116992771199516696) (lf 31338833158153) (lf 31338833158153)) (node (lf 1477237858288304136) (lf 972885278027612228) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 13429788193594314407980) (lf 8560280123490093989908) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1155085) (lf 117658683621400) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 819749694476828716) (lf 3154468903) (lf 3154468903)) (node (lf 5973385237) (lf 6789149491433807593480) (lf 5973385237) (lf 5973385237)) (node (lf 141303956185273) (lf 1062960569982205988) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5838921751) (lf 138546787123235) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 1117009263874179136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990912328639266970) (lf 6567707499954620760076) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105597) (lf 8707908135768241799218) (lf 2105597) (lf 2105597))) (node (node (lf 8117414155484147122316) (lf 954857684640038928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107771) (lf 945860935041040404) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 801722100888141844) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 8560280149878373056580) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 127555698237576) (lf 6862945485923151052828) (lf 127555698237576) (lf 127555698237576)) (node (lf 13624713357) (lf 1044946171204460618) (lf 13624713357) (lf 13624713357)) (node (lf 131407344877742) (lf 972870983906312228) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 92369916117032) (lf 1171471) (lf 1171471)) (node (lf 7583686697) (lf 94565516820524) (lf 7583686697) (lf 7583686697)) (node (lf 990910679573217428) (lf 7305712368694143107080) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16980598971) (lf 7305757421183091310630) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210772) (lf 117658683834454) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 9298276022413756923988) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 945832893064970252) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 8117459206319666413624) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 954863182198259728) (lf 1237135) (lf 1237135)) (node (lf 138551150198956) (lf 108864469516324) (lf 138551150198956) (lf 138551150198956)) (node (lf 7047274567) (lf 8560036929110215540756) (lf 7047274567) (lf 7047274567)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 1134992876326354972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 50033618231379) (lf 6936606350433440595976) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389599347) (lf 891813885987192868) (lf 8389599347) (lf 8389599347))) (node (node (lf 10134659219) (lf 107214061174830) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 837765195719196718) (lf 3959873587) (lf 3959873587)) (node (lf 135804116066455) (lf 7453331357280361742344) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 7453367404769078444074) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 4295163920) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023577) (lf 666609717040283660) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 7231925394598193938444) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 7969876248729490063420) (lf 3473693) (lf 3473693))) (node (node (lf 1400995) (lf 116555749425168) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 860288695306485802) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 7231952420594004721684) (lf 8121098345) (lf 8121098345)) (lf 3457359)))) (node (node (node (node (lf 1138821) (lf 3277149) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 94562295316504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 972882535221231672) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943819) (lf 7748524305053594992660) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033385995) (lf 10939662352) (lf 5033385995) (lf 5033385995)) (node (lf 59927477723149) (lf 92366493450280) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933972369429) (lf 765686706262540296) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 1044942872669356068) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 1116999922454822970) (lf 117108525670533) (lf 117108525670533)) (node (lf 499769) (lf 1135007169977909302) (lf 499769) (lf 499769)) (node (lf 16711885013) (lf 8560199052099731406856) (lf 16711885013) (lf 16711885013)) (node (lf 2056383) (lf 8117450195821876772914) (lf 2056383) (lf 2056383))) (node (node (lf 103914654638229) (lf 92363272028176) (lf 103914654638229) (lf 103914654638229)) (node (lf 7010609527555859234970) (lf 1062954524816015372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876163) (lf 8560172032700990390284) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 7748524331441874059332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1409359877) (lf 1409359877)) (node (lf 7046897705) (lf 7516717080) (lf 7046897705) (lf 7046897705)) (node (lf 12175328519692063694914) (lf 1044942872669577284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 139104127639725) (lf 891803990382395428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887652990688889487364) (lf 136352529055768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 9150404810258172526636) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704818709) (lf 7969741112153366380552) (lf 5704818709) (lf 5704818709)) (node (lf 1153058410315186360) (lf 990910671452045348) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642887) (lf 116561319460942) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 1135026961187029056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 7748299120674179547148) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 8117414170323392626744) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 1116987273641295888) (lf 270351) (lf 270351)) (node (lf 8389140541) (lf 1062954525352886292) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 891794094777729044) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 8560235114981610897478) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 774704902110019612) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613965) (lf 1062964968028889170) (lf 1613965) (lf 1613965)) (node (lf 13577380161132323242088) (lf 828760191729549348) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222791) (lf 94568939257900) (lf 11745222791) (lf 11745222791)) (node (lf 4362444841) (lf 9150539918246993887276) (lf 4362444841) (lf 4362444841)) (node (lf 1761367) (lf 8707664918298619166728) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 8707745999584586399782) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 119859854573658) (lf 1269787) (lf 1269787)) (node (lf 66524816023607) (lf 1135043453861691504) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1062926485121433612) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7969903268128231079992) (lf 3440913) (lf 3440913))) (node (node (lf 2214830105) (lf 102258876825616) (lf 2214830105) (lf 2214830105)) (node (lf 532543) (lf 115461539381284) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 6936741465019331723284) (lf 16040927463) (lf 16040927463)) (lf 3424585))) (node (node (node (lf 1677860873) (lf 13086515224) (lf 1677860873) (lf 1677860873)) (node (lf 3020251173) (lf 6862963506918730334248) (lf 3020251173) (lf 3020251173)) (node (lf 120410953392339) (lf 8117197971152999383048) (lf 120410953392339) (lf 120410953392339)) (node (lf 1024121) (lf 990893079265738788) (lf 1024121) (lf 1024121))) (node (node (lf 12013723795) (lf 95668451278894) (lf 12013723795) (lf 12013723795)) (node (lf 133602945163411) (lf 981880382318706734) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108004270018969750) (lf 8560136001704948105224) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1153060609606910140) (lf 8707755008982864412714) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 51129505521677) (lf 119852807421968) (lf 51129505521677) (lf 51129505521677)) (node (lf 16644513974) (lf 860280996711710732) (lf 16644513974) (lf 16644513974)) (node (lf 1810649) (lf 6936804511016068513804) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 7969885255928744820796) (lf 3408159) (lf 3408159))) (node (node (lf 88858040197222780681601030) (lf 1135026961187029008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 990885382885965866) (lf 1663171) (lf 1663171)) (node (lf 136904835915945) (lf 8117396136133673811988) (lf 136904835915945) (lf 136904835915945)) (lf 3227987)))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 1116987273641295896) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047159879) (lf 990896933999181884) (lf 7047159879) (lf 7047159879)) (node (lf 15772246187) (lf 8707754996888236507156) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 107212852920344) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884109) (lf 954855487496159272) (lf 130304812884109) (lf 130304812884109)) (node (lf 5704933445) (lf 882780298319003656) (lf 5704933445) (lf 5704933445)) (node (lf 8121032793) (lf 972886377069330468) (lf 8121032793) (lf 8121032793))) (node (node (lf 116558232961156) (lf 117658683621440) (lf 116558232961156) (lf 116558232961156)) (node (lf 4093943829) (lf 954865383100809274) (lf 4093943829) (lf 4093943829)) (node (lf 104576584825608357357961242) (lf 8560235080896750436360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058960071049406) (lf 8560181060790966075442) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 103914386137229) (lf 92366493253648) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 860278798225293332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 8707754992490189996044) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 8707755023276515573828) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 116555749425176) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291233317385788735498) (lf 990900776048754758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 990883183660941348) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049483) (lf 107212853215260) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 94563235004460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785989) (lf 7231889363602151653384) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153058409375531192) (lf 1062970465587003428) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 48929945346057) (lf 13087146062) (lf 48929945346057) (lf 48929945346057)) (node (lf 7010591510958326464662) (lf 963886874261880910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 747674506507878412) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 7748515317645549535288) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 95661806960656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094009373) (lf 105014769303588) (lf 4094009373) (lf 4094009373)) (node (lf 827461) (lf 990873288056274964) (lf 827461) (lf 827461)) (node (lf 3522881) (lf 8560280150977884684358) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 96218878664843) (lf 783712101364776988) (lf 96218878664843) (lf 96218878664843)) (node (lf 14832672909) (lf 1062970465587028060) (lf 14832672909) (lf 14832672909)) (node (lf 942131) (lf 909824986230177828) (lf 942131) (lf 942131))) (node (node (lf 1140957193) (lf 963864889196724268) (lf 1140957193) (lf 1140957193)) (node (lf 7583834157) (lf 981879284283686956) (lf 7583834157) (lf 7583834157)) (node (lf 103367511432038389123694614) (lf 7453313342881852227592) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389615725) (lf 8707908129171172032550) (lf 8389615725) (lf 8389615725))) (node (node (lf 10537361555) (lf 138551552344176) (lf 10537361555) (lf 10537361555)) (node (lf 4362543145) (lf 860290892048072712) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 8707610877302113878028) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 8117513249515194957880) (lf 3408153) (lf 3408153))) (node (node (lf 4362346521) (lf 116553870213136) (lf 4362346521) (lf 4362346521)) (node (lf 1564859) (lf 120959097602084) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 7231925398996240449556) (lf 16040911047) (lf 16040911047)) (lf 3162443))) (node (node (node (lf 92368171745412) (lf 107213926793232) (lf 92368171745412) (lf 92368171745412)) (node (lf 24741897609229) (lf 9297933724652820332584) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410819158163) (lf 6124985639985762959368) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724936103172049240148) (lf 891816085010481188) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 14161436819) (lf 107214598160438) (lf 14161436819) (lf 14161436819)) (node (lf 1089971177395601554) (lf 8043735274921919152174) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526426882133) (lf 7748515291257270468616) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060608667254972) (lf 8707908131370195288106) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 51131384569869) (lf 756690501989793808) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064487979) (lf 828739303625916428) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777825) (lf 7748461250260765179916) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 7969903270327254335548) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 774704900767711256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15369674949) (lf 860288695843356722) (lf 15369674949) (lf 15369674949)) (node (lf 128108541542568) (lf 7305757411287486660628) (lf 128108541542568) (lf 128108541542568)) (lf 3359063))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (node (lf 127005875314855) (lf 819747494782369816) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839118407) (lf 972882534818578482) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 8560136008302017871892) (lf 7315742795) (lf 7315742795))) (node (node (lf 11275411588) (lf 13086752784) (lf 11275411588) (lf 11275411588)) (node (lf 3020201997) (lf 837761893963087912) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 7305577260705321746440) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 1044938474622779428) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946361877) (lf 107214598438966) (lf 1946361877) (lf 1946361877)) (node (lf 466995) (lf 954863182198341686) (lf 466995) (lf 466995)) (node (lf 8120901717) (lf 7453376393276635529224) (lf 8120901717) (lf 8120901717)) (node (lf 115457138689183988937637950) (lf 8117396152626348228658) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736230924) (lf 954848888546885648) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 94905178124557991190806554) (lf 891789698409218060) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 7231970430594467725324) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 8117540273311982485564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 100059853537304) (lf 3825541157) (lf 3825541157)) (node (lf 7046995977) (lf 909834889686761540) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930605) (lf 8117540251321749930004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624369291) (lf 13086752792) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877763674252) (lf 783720897457799212) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 51133264076821) (lf 990866690986508296) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905775456441) (lf 972888576092618788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838675991) (lf 7516741696) (lf 5838675991) (lf 5838675991)) (node (lf 31339772796967) (lf 963886874261880896) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 8707908112678497615880) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 8560262125584258891826) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 837764092583575568) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 882786897200971796) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 8707908114877520871436) (lf 1990851) (lf 1990851)) (node (lf 3522871) (lf 8117540277710028996676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 127554691580040) (lf 136347495825432) (lf 127554691580040) (lf 127554691580040)) (node (lf 1941707) (lf 990902981514461258) (lf 1941707) (lf 1941707)) (node (lf 7449731119) (lf 846770192460890148) (lf 7449731119) (lf 7449731119))) (node (node (lf 11610988677) (lf 1116999920441557020) (lf 11610988677) (lf 11610988677)) (node (lf 7583686701) (lf 1116987273641459756) (lf 7583686701) (lf 7583686701)) (node (lf 121510330671253) (lf 6789203534629336137736) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980599027) (lf 7969822193439333613606) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846089) (lf 116561319690324) (lf 48932092846089) (lf 48932092846089)) (node (lf 1515577) (lf 981901274516242516) (lf 1515577) (lf 1515577)) (node (lf 1567320846287667228) (lf 882782497342259212) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 3293449) (lf 7453376419664914595896) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 1116988373152940048) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 105015977410596) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 6936723450620822208532) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 8560280160873489334360) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 9297996768450533867548) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 6272523563778688778248) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 1062947375842476068) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 7583834129) (lf 819750797209681966) (lf 7583834129) (lf 7583834129)) (node (lf 119311441649815) (lf 8707691939896383438856) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672121417788) (lf 8707691958588081111082) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 95660598820880) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 1044940126038065160) (lf 8120639513) (lf 8120639513)) (node (lf 16980353237) (lf 8707628891700623392780) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 8707854095871248138296) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 7516831760) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 860285396503117862) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 8560090972305744085012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3539291) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 92366493253656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 126458200121538) (lf 1062954527366152242) (lf 126458200121538) (lf 126458200121538)) (node (lf 16846266603) (lf 7969876226739257507860) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 117658683621392) (lf 2885787659) (lf 2885787659)) (node (lf 7315234829) (lf 954855485616947240) (lf 7315234829) (lf 7315234829)) (node (lf 51133264076883) (lf 8559955857719852957704) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880279) (lf 945863679390810148) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704491029) (lf 102265520767034) (lf 5704491029) (lf 5704491029)) (node (lf 417829) (lf 954863184077553718) (lf 417829) (lf 417829)) (node (lf 14564384981) (lf 8560181037701221892104) (lf 14564384981) (lf 14564384981)) (node (lf 2105535) (lf 8707709977384637136946) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 783718697226534928) (lf 103914386186381) (lf 103914386186381)) (node (lf 103916399583387) (lf 990868890211549196) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 8707709956493916209164) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 8707854098070271393852) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 102258876825624) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 990899682979577924) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 8707908119275567382548) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 15944059559947) (lf 117660831105048) (lf 15944059559947) (lf 15944059559947)) (node (lf 91277957943849737030778894) (lf 7822239236948668891180) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241820741) (lf 6936723444023752441864) (lf 6241820741) (lf 6241820741)) (node (lf 141303956054201) (lf 990907372917112868) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159251) (lf 138546787147840) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 1135023662652096576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241050) (lf 6789068428839538032652) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 2105593) (lf 7231970454783723536440) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 963864884028997648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 972882532805312532) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 828743699055018004) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 8707908145663846449220) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 756690503600504860) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 1062960575552520266) (lf 15906463885) (lf 15906463885)) (node (lf 7584211049) (lf 990885382684229668) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301739535) (lf 963862690173468712) (lf 5301739535) (lf 5301739535)) (node (lf 4362461201) (lf 7896161321232462676012) (lf 4362461201) (lf 4362461201)) (node (lf 972894631594852500) (lf 7969795155348894924808) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846315739) (lf 8560136018197622521894) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252196339615170568) (lf 117660831318102) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8120639543) (lf 9298140915524447191126) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 972854491231846412) (lf 14832853149) (lf 14832853149)) (node (lf 3293453) (lf 8560181064089500958776) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 100063074762768) (lf 1564823) (lf 1564823)) (node (lf 138551150198940) (lf 108858027065380) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 8707610881700160389140) (lf 7047274535) (lf 7047274535)) (lf 3293511))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 954848890426392604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102158438020456222141603906) (lf 7231754255613330292744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121114709) (lf 909828284765110308) (lf 8121114709) (lf 8121114709))) (node (node (lf 10403094675) (lf 954858789453594670) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 95662746632238) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1108004270019068102) (lf 7748479262460251439112) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304224522429) (lf 8560172049193664806954) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618171440365453450) (lf 5234688016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 105012755988492) (lf 66524279021593) (lf 66524279021593)) (node (lf 778331) (lf 7969795157547918180364) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 8117450201319434911804) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 1117009263874179088) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 882810541734133802) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 7453313349478921994260) (lf 7584161833) (lf 7584161833)) (lf 3490127)))) (node (node (node (node (lf 1204357) (lf 3293533) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 954857684640038936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973270597) (lf 1044940129259290680) (lf 5973270597) (lf 5973270597)) (node (lf 16040943787) (lf 7969885233938512265236) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 13087146000) (lf 5033517067) (lf 5033517067)) (node (lf 103915460059277) (lf 1116985074618204200) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 801715503818375176) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 1062957271447273508) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 1135014320964337722) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825508373) (lf 102262098100282) (lf 3825508373) (lf 3825508373)) (node (lf 136354006221012) (lf 8707773004689676255240) (lf 136354006221012) (lf 136354006221012)) (node (lf 2023663) (lf 8560172053591711318066) (lf 2023663) (lf 2023663))) (node (node (lf 121506840682645) (lf 954855485616750608) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227824150620029098) (lf 1062926485121916940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876131) (lf 8707745985290935238668) (lf 1876131) (lf 1876131)) (node (lf 3309867) (lf 7969885260326791331908) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3342701) (lf 2483101701) (lf 2483101701)) (node (lf 7046766601) (lf 136347495432216) (lf 7046766601) (lf 7046766601)) (node (lf 12175256455500754599946) (lf 1062957277017636932) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726061) (lf 909818389160312868) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652997286160605194) (lf 138551552344088) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403384938639) (lf 837764092986343468) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510599237843) (lf 8560036922513145774088) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153058410315055288) (lf 1044953867785797668) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429905047) (lf 117660831105102) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 136347495825472) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 8117234002149041668108) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 8560136028093227171896) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 1135001672419213328) (lf 221207) (lf 221207)) (node (lf 35738221912093) (lf 1062930883168428052) (lf 35738221912093) (lf 35738221912093)) (node (lf 893029) (lf 909808493555646484) (lf 893029) (lf 893029)) (node (lf 3440961) (lf 8117540278809540624454) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 7822194192156302082076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1941725) (lf 990910671653404760) (lf 1941725) (lf 1941725)) (node (lf 1990771) (lf 846774590507466788) (lf 1990771) (lf 1990771))) (node (node (lf 95667109314694) (lf 107213926957100) (lf 95667109314694) (lf 95667109314694)) (node (lf 3020234769) (lf 9298113870836938735660) (lf 3020234769) (lf 3020234769)) (node (lf 48934106587207) (lf 6936804508817045258248) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 8117459196424061763622) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1117012567442522202) (lf 3959660571) (lf 3959660571)) (node (lf 31339772715033) (lf 105012487553032) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 6789149493632830849036) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 8117477220718175928376) (lf 3457297) (lf 3457297))) (node (node (lf 2214830097) (lf 102262098051088) (lf 2214830097) (lf 2214830097)) (node (lf 516155) (lf 115455096930340) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 8707628896098669903892) (lf 16577798375) (lf 16577798375)) (lf 3457353))) (node (node (node (lf 2751602697) (lf 13086425104) (lf 2751602697) (lf 2751602697)) (node (lf 4094009387) (lf 774711499179786280) (lf 4094009387) (lf 4094009387)) (node (lf 133605092925651) (lf 8559919828922833928200) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121000021) (lf 1044936275599491108) (lf 8121000021) (lf 8121000021))) (node (node (lf 14161207443) (lf 1116988376039227438) (lf 14161207443) (lf 14161207443)) (node (lf 133603213598867) (lf 95665028333614) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108003719927611542) (lf 8707709954294892953608) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153060609606779068) (lf 7748542331546732412970) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 33537050976269) (lf 7516389392) (lf 33537050976269) (lf 33537050976269)) (node (lf 136351858475176) (lf 765688908842614796) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832836769) (lf 7231952416195958210572) (lf 14832836769) (lf 14832836769)) (node (lf 3440927) (lf 8117459208518689669180) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952419553314) (lf 136347495825424) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1728707) (lf 1044940128319766570) (lf 1728707) (lf 1728707)) (node (lf 136904835899561) (lf 8560117993903508357140) (lf 136904835899561) (lf 136904835899561)) (lf 3277139)))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 819750793317302296) (lf 57727112241189) (lf 57727112241189)) (node (lf 5973270537) (lf 990895278490615868) (lf 5973270537) (lf 5973270537)) (node (lf 9224444023324234301610) (lf 8560199058696801173524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 95668450738200) (lf 13624254603) (lf 13624254603)) (node (lf 103365704237196) (lf 963862686750916648) (lf 103365704237196) (lf 103365704237196)) (node (lf 46734814781461) (lf 891787497707962376) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 990900775847247908) (lf 8121032761) (lf 8121032761))) (node (node (lf 954848892909928580) (lf 117660831105088) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499749) (lf 1135009369001164858) (lf 499749) (lf 499749)) (node (lf 104576584825608357357895706) (lf 8560262102494514708488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 8117477217419641045042) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 1116985074618007568) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 860280997248581652) (lf 1548349) (lf 1548349)) (node (lf 1892515) (lf 8117513225325939146764) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 7969903274725300846660) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402121) (lf 1117009263874179096) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698504331) (lf 1044943978019749958) (lf 14698504331) (lf 14698504331)) (node (lf 16980484269) (lf 1044926379994693668) (lf 16980484269) (lf 16980484269))) (node (node (lf 10537246859) (lf 89620667285532) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664227982) (lf 954857684640202796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 7305676339897124077576) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 1062977062656868388) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 136352529055822) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 138546787516494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716436) (lf 765688905285795852) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3293443) (lf 7969876246530466807864) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 954858784151683088) (lf 1319067) (lf 1319067)) (node (lf 8389107757) (lf 105015306240036) (lf 8389107757) (lf 8389107757)) (node (lf 827429) (lf 1044916484390027284) (lf 827429) (lf 827429)) (node (lf 3547567) (lf 8707854103567829532742) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 129204361732267) (lf 783712104586002460) (lf 129204361732267) (lf 129204361732267)) (node (lf 15906414733) (lf 1062977068226936936) (lf 15906414733) (lf 15906414733)) (node (lf 7718199347) (lf 945853783786012708) (lf 7718199347) (lf 7718199347))) (node (node (lf 2214731789) (lf 94565516541987) (lf 2214731789) (lf 2214731789)) (node (lf 7583670289) (lf 1116987273641852972) (lf 7583670289) (lf 7583670289)) (node (lf 119311441748167) (lf 7748461248061741924360) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389501021) (lf 6789203553321033809962) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537361547) (lf 1135043458626453624) (lf 10537361547) (lf 10537361547)) (node (lf 4362543129) (lf 882780300131205128) (lf 4362543129) (lf 4362543129)) (node (lf 14832803997) (lf 6789167508031340363788) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 8707809059874974351416) (lf 3424537) (lf 3424537))) (node (node (lf 4362346513) (lf 117653516058640) (lf 4362346513) (lf 4362346513)) (node (lf 1564855) (lf 120952655151140) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 7305712375291212873748) (lf 16040911015) (lf 16040911015)) (lf 3195211))) (node (node (node (lf 9195012228) (lf 100066497314832) (lf 9195012228) (lf 9195012228)) (node (lf 59926403964965) (lf 783718698434543656) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361377491) (lf 6567707497755597504520) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 909830483788398628) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 954863187500105782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 954858786031042606) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106603545) (lf 7969876220142187741192) (lf 48934106603545) (lf 48934106603545)) (node (lf 1056891) (lf 6936804531906789441586) (lf 1056891) (lf 1056891))) (node (node (lf 85835946946058649289785356) (lf 774704900767711248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 94902964506261946789871642) (lf 860290892316508172) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 140752254075040) (lf 7969822179145682452492) (lf 140752254075040) (lf 140752254075040)) (node (lf 3195173) (lf 8117477222917199183932) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 85766202163224) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295801989) (lf 882810542271004722) (lf 14295801989) (lf 14295801989)) (node (lf 136355080093864) (lf 7453331363877431509012) (lf 136355080093864) (lf 136355080093864)) (lf 3408215))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 837761893560287256) (lf 100617059360903) (lf 100617059360903)) (node (lf 6912860231) (lf 990896933328093234) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 8707709960891962720276) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 10939383824) (lf 1138699) (lf 1138699)) (node (lf 7315234853) (lf 7822257249148155150376) (lf 7315234853) (lf 7315234853)) (node (lf 8929206032956583854226) (lf 7748299118475156291592) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 1062952873400696868) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 1116999922186387510) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094058533) (lf 100063074844726) (lf 4094058533) (lf 4094058533)) (node (lf 5973385241) (lf 7748524298456525225992) (lf 5973385241) (lf 5973385241)) (node (lf 2105595) (lf 8560118010396182773810) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 85769423388688) (lf 86322065875085) (lf 86322065875085)) (node (lf 103916399648939) (lf 909804096918732812) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 7305757406889440149516) (lf 942187) (lf 942187)) (node (lf 3211559) (lf 8560262131081817030716) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 2751766537) (lf 954863182198259736) (lf 2751766537) (lf 2751766537)) (node (lf 7047159817) (lf 909834883244310596) (lf 7047159817) (lf 7047159817)) (node (lf 110016824881924623630630956) (lf 8560262109091584475156) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624500363) (lf 13086867480) (lf 13624500363) (lf 13624500363)) (node (lf 129754989961356) (lf 783720900679024684) (lf 129754989961356) (lf 129754989961356)) (node (lf 5973385285) (lf 1044909887320260616) (lf 5973385285) (lf 5973385285)) (node (lf 136905775325369) (lf 990902974870536228) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691175955) (lf 13087146048) (lf 3691175955) (lf 3691175955)) (node (lf 93694038668630720082395158) (lf 981901273039798336) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003407790235) (lf 666609713080860684) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 8707836078174203740210) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939732) (lf 94562295316496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094124077) (lf 909832138022010900) (lf 4094124077) (lf 4094124077)) (node (lf 1990819) (lf 747678904554389524) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 8560262135479863541828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 138546787516440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663117) (lf 990902975072010314) (lf 1663117) (lf 1663117)) (node (lf 16040943791) (lf 882798990016725028) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611119757) (lf 1135014318951071772) (lf 11611119757) (lf 11611119757)) (node (lf 4362461225) (lf 1135001672419377196) (lf 4362461225) (lf 4362461225)) (node (lf 990910679573217476) (lf 6936777487219280986120) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980599019) (lf 8117396146029278461990) (lf 16980599019) (lf 16980599019))) (node (node (lf 84626873552489231146975240) (lf 1117009268907638868) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362543159) (lf 1117009263874408532) (lf 4362543159) (lf 4362543159)) (node (lf 14832853205) (lf 891789696731217932) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7748524324844804292664) (lf 3178765) (lf 3178765))) (node (node (lf 1269903) (lf 1135002771930857488) (lf 1269903) (lf 1269903)) (node (lf 139100905906333) (lf 107764957872164) (lf 139100905906333) (lf 139100905906333)) (node (lf 129757943210180) (lf 7231871355800711905300) (lf 129757943210180) (lf 129757943210180)) (node (lf 3342661) (lf 8707908156658962727000) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 954848888547180572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12322920488879339913230) (lf 6567671468958578475016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 846777889042399268) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 837765199141748782) (lf 3422773267) (lf 3422773267)) (node (lf 11216124835161132335144) (lf 9150404811357684154414) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 135804250415255) (lf 7231970428395444469768) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067180221) (lf 8707709972986590625834) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627467) (lf 100059182202896) (lf 12550627467) (lf 12550627467)) (node (lf 35737953443865) (lf 1062924286098661384) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832803997) (lf 6789203536828359393292) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 8707908139066776682552) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 138546787237904) (lf 417827) (lf 417827)) (node (lf 565315) (lf 909818390569893926) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 8707664924895688933396) (lf 1908841) (lf 1908841)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 1116985074618007576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117661100425350) (lf 882806688410271800) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906726091) (lf 8117450179329202356244) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 117660831105040) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723173) (lf 963862685005905960) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972369477) (lf 8707529810309797806088) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880247) (lf 972885277557686308) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 954870335869190202) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 417813) (lf 963870383332311094) (lf 417813) (lf 417813)) (node (lf 136903762043093) (lf 8707754990291166740488) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056439) (lf 7305793456577180106802) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 819747494782369808) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001394393259) (lf 1044940126306500620) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 7305793435686459179020) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 8707908141265799938108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1089541) (lf 3244397) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1135009369000722456) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979639883) (lf 990899676537126980) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314358828) (lf 828753594659684388) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740152582149) (lf 119859854393368) (lf 24740152582149) (lf 24740152582149)) (node (lf 96218744414351) (lf 7896026213243641315372) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 7305658325498614562824) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 1044950569250865188) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14429642899) (lf 138551552344128) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 117655261069376) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820175514) (lf 6936642381429482881036) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162371) (lf 7305757431078695960632) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 981879282806915088) (lf 270363) (lf 270363)) (node (lf 4362575917) (lf 990873288258060308) (lf 4362575917) (lf 4362575917)) (node (lf 860261) (lf 846758097832935444) (lf 860261) (lf 860261)) (node (lf 3350935) (lf 8560199086184591867974) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 756690506821730332) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810629) (lf 1062960569982378058) (lf 1810629) (lf 1810629)) (node (lf 7584194665) (lf 1044928579017981988) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301985295) (lf 783720904101576748) (lf 5301985295) (lf 5301985295)) (node (lf 7583834159) (lf 8043735273822407524396) (lf 7583834159) (lf 7583834159)) (node (lf 990909030104334484) (lf 8117369107938839773192) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315707) (lf 8707709970787567370278) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210760) (lf 1117010368419266646) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558569) (lf 9298276023513268551766) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 990868890009763852) (lf 139103053766869) (lf 139103053766869)) (node (lf 3326221) (lf 8707755016679445807160) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 1116992771199516688) (lf 1564815) (lf 1564815)) (node (lf 1135011022429847708) (lf 111063492804644) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7986798663) (lf 6567806583544469602324) (lf 7986798663) (lf 7986798663)) (lf 3342663))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 8633913991695749628042) (lf 9298113862040845713436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 7305541231908302716936) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389550165) (lf 945857082320945188) (lf 8389550165) (lf 8389550165))) (node (node (lf 12013707411) (lf 954870335063883822) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 954858784151830574) (lf 102816619585683) (lf 102816619585683)) (node (lf 972895731106496662) (lf 7969840191345168711688) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104127525053) (lf 8707746001783609655338) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1286173) (lf 116553869885456) (lf 1286173) (lf 1286173)) (node (lf 136901614297257) (lf 76972189581324) (lf 136901614297257) (lf 136901614297257)) (node (lf 778327) (lf 8560090967907697573900) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 8560172059089269456956) (lf 3522845) (lf 3522845))) (node (node (lf 88255274378863047984037892) (lf 1135023662652096528) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 882798991828877354) (lf 1614019) (lf 1614019)) (node (lf 8121032745) (lf 7748461254658811691028) (lf 8121032745) (lf 8121032745)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 963864884028997656) (lf 1384489) (lf 1384489)) (node (lf 7047012421) (lf 882808887433527356) (lf 7047012421) (lf 7047012421)) (node (lf 16846250187) (lf 8117459186528457113620) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 136352529055760) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884139) (lf 1134999473396121640) (lf 130304812884139) (lf 130304812884139)) (node (lf 6241820755) (lf 828737101985251336) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 909835981346619428) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 13086867520) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466981) (lf 1135009369000771642) (lf 466981) (lf 466981)) (node (lf 1794139) (lf 7969939270536971042824) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 8707746006181656166450) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 963862685005709328) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150620029082) (lf 105013292859412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925351) (lf 7969885229540465754124) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 8117459212916736180292) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999369) (lf 138546787123224) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328513094792527882) (lf 1062957271447494724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484325) (lf 945847186716147748) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652997285959254020) (lf 783715955829489692) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 837764096207568940) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311307530437) (lf 8707610875103090622472) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531562716496056) (lf 1062968266563715108) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 963870385950048390) (lf 119857706909774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100617327796375) (lf 138546787516480) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 8559955859918876213260) (lf 51133398294557) (lf 51133398294557)) (node (lf 3227907) (lf 7305793459875714990136) (lf 3227907) (lf 3227907))) (node (node (lf 221199) (lf 819750793317302288) (lf 221199) (lf 221199)) (node (lf 68723839311917) (lf 105014500835364) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 945837291111481364) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 8560262136579375169606) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 774704905331245084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810573) (lf 1062968266563772504) (lf 1810573) (lf 1810573)) (node (lf 1007731) (lf 882803388063301668) (lf 1007731) (lf 1007731))) (node (node (lf 1140973581) (lf 94568939372588) (lf 1140973581) (lf 1140973581)) (node (lf 7583670313) (lf 963864885774172204) (lf 7583670313) (lf 7583670313)) (node (lf 103367511432038939215151126) (lf 7231952413996934955016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 8707755006783841157158) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 1135026965952036954) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136297) (lf 74773166325768) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 6936723446222775697420) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 8707773031077955321912) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 1135009369000722448) (lf 4362346525) (lf 4362346525)) (node (lf 516151) (lf 118760074313764) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 6789203541226405904404) (lf 15638257863) (lf 15638257863)) (lf 3490121))) (node (node (node (lf 2751668233) (lf 107212852920336) (lf 2751668233) (lf 2751668233)) (node (lf 3020251149) (lf 774711502401011752) (lf 3020251149) (lf 3020251149)) (node (lf 118211795902611) (lf 8707493781512778776584) (lf 118211795902611) (lf 118211795902611)) (node (lf 991317) (lf 1062950674377408548) (lf 991317) (lf 991317))) (node (node (lf 12013756563) (lf 1135002774548742190) (lf 12013756563) (lf 12013756563)) (node (lf 837769598262853778) (lf 1116988373153087534) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 8560262121186212380714) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 51129237020685) (lf 136347495104528) (lf 51129237020685) (lf 51129237020685)) (node (lf 16644513960) (lf 860285394758287372) (lf 16644513960) (lf 16644513960)) (node (lf 1810593) (lf 7305739392490930634764) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 8560181066288524214332) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 138546787516432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1062954526829281322) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 8707691946493453205524) (lf 136355080093924) (lf 136355080093924)) (lf 3293523)))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (node (lf 3825541159) (lf 95661806960664) (lf 3825541159) (lf 3825541159)) (node (lf 7047012361) (lf 1062952873400983612) (lf 7047012361) (lf 7047012361)) (node (lf 1941613) (lf 7969939277134040809492) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 107214061027352) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961386) (lf 981877085260431400) (lf 129754989961386) (lf 129754989961386)) (node (lf 5704933397) (lf 909801896485879816) (lf 5704933397) (lf 5704933397)) (node (lf 8120901689) (lf 1044943972181000228) (lf 8120901689) (lf 8120901689))) (node (node (lf 116558702747780) (lf 119859854393408) (lf 116558702747780) (lf 116558702747780)) (node (lf 499733) (lf 116553870327872) (lf 499733) (lf 499733)) (node (lf 121510733439179) (lf 8707836055084459556872) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 8560199075189475590194) (lf 8658067569) (lf 8658067569))) (node (node (lf 121508719730837) (lf 1134999473395925008) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362575931) (lf 860285395295158292) (lf 4362575931) (lf 4362575931)) (node (lf 1990891) (lf 8560262104693537964044) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 7969939303522319876164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160329) (lf 1135023662652096536) (lf 128105521160329) (lf 128105521160329)) (node (lf 1053962173196812426) (lf 1062958370959122502) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135037413930598572) (lf 1062940778772611108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988683) (lf 107212853329948) (lf 11610988683) (lf 11610988683)) (node (lf 8781505959233624260750) (lf 963864884029161516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 7453250292487068925960) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 6789203551122010554406) (lf 8389615707) (lf 8389615707))) (node (node (lf 48929945329673) (lf 138551552344142) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651925142) (lf 963886876006727764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1567303803656110108) (lf 801717702841630732) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3318163) (lf 8117450199120411656248) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 963865983540641808) (lf 1319063) (lf 1319063)) (node (lf 8389107741) (lf 101159298072612) (lf 8389107741) (lf 8389107741)) (node (lf 6778560549) (lf 1062930883167944724) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 8707908146763358076998) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 102815948431499) (lf 9297942725255005323292) (lf 102815948431499) (lf 102815948431499)) (node (lf 15906611341) (lf 1062977062656868447) (lf 15906611341) (lf 15906611341)) (node (lf 16577880275) (lf 972875381952888868) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 94568939651116) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362412049) (lf 1135001672419770412) (lf 4362412049) (lf 4362412049)) (node (lf 135804250415315) (lf 7969822176946659196936) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389500989) (lf 7231952432688632627242) (lf 8389500989) (lf 8389500989))) (node (node (lf 12550643867) (lf 85763786211344) (lf 12550643867) (lf 12550643867)) (node (lf 8120705081) (lf 891817738707189768) (lf 8120705081) (lf 8120705081)) (node (lf 2072797) (lf 6936741460621285212172) (lf 2072797) (lf 2072797)) (node (lf 3473689) (lf 8117540271112959230008) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 7516717072) (lf 1319069) (lf 1319069)) (node (lf 1564847) (lf 127556167467044) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 7453286327881157722132) (lf 16577781959) (lf 16577781959)) (lf 3244363))) (node (node (node (lf 92368171745412) (lf 107214597963792) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477723179) (lf 783718701655769128) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092909203) (lf 6789068426640514777096) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 945859281344233508) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 963865985285799982) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 8117450172732132589576) (lf 8120901719) (lf 8120901719)) (node (lf 1056887) (lf 7231952437086679138354) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 783712100156669968) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665770) (lf 846753702135431180) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876645) (lf 8117396131735627300876) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 8560199080687033729084) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196615) (lf 85769423388696) (lf 96218610196615) (lf 96218610196615)) (node (lf 15369543813) (lf 882803389875388466) (lf 15369543813) (lf 15369543813)) (node (lf 136355080077480) (lf 7748479269057321205780) (lf 136355080077480) (lf 136355080077480)) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p32064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0e36684790a591cfe361815907011ce62ae857c835b199c07d82fa835706ac0de81ac8e63162c81c862c84a71df404ec85b0e85009e2c885950b56009c7b085c11ce23d8c0f0809d206e0c74798873f18260c348228f030f7e1f0417e87310e720de41c3878f105e3b8c3038253059618a239fc0271ec239c42e0904a813b1e0439f87c5013a1e34798409d8f021cfc3e2877f0e7220bc0138f610b863cf41f38e71008617047b185ab0dbe0a3c1fc862d013a18147a9478d804e3d842e18f3d0b823d8c8208d7d07ce39c402185ab205a0fe46f8848b0096066c3c6811ca08b009c7b085c31e7a17047b190411afa0f9c73880430b560c8418e830d1be23cc478180ef0096066c08e848b07f140de0138f610b863cf473880430b823d8c2d585950b1e3f64138827d206e411a013c02719be39c41179073208a3d4c2d590490b8a3d8c30282871fb21dfc39c882f20b6193c313505ba092171482d8f62a0eb012c35dc19b02291ade35d87090d6d41ce01a8e70a08b4114838c4411e7941be315906da0a61dfa835c6c90de141a63fd88690eb1027625984ad093637c47af8f5901e20272833c4251e7941961178fd88a3f1b7431641ef8e7220bc314409d8b261644245849b0a3d009e04e8f630b8a3cf401381ee813b027473850358b261634208409d8c3e07bc2f385c7206a0272821c58b207320b442c881a813b179c30f85c703de40dc7a9809d1afa00ec81c878f0e621dec8219063861a3c0a81cc1ef1ea6029c7718607206e0784043825706f240e2830c64f0c51417e024807ca0b71b742278f5e9ffb181431441ef9ce207bc02383211be107be73881ef0b2a164c0168c1386420c346f880ef1e051e361f3902d07f237c424d80f11eb107be0f7905f1e6216542c78c131ce200ec6be878d1dc60a5482d826c8f1b07bc738805f1d8a08748308f6303c601847a485cb00a60aac7fe878ca0c3171473880431e79417e18e8e708f0b03240c3819103a107be02f8ec500c23d243c281ef20bb105c79e505b80ba016c008905120b30e340e850579fee20b282ac7c120a721344175051832e0322826c18d03a107be0f185ab0b2a163c2e28e711ec608740f7827104fa411e147830d208e3b8a3c2ce7100a601847a4877b0e621e1402f8ec503c6172c10e81f7209a413e1558ee2a09b01847a485cb00be3b143bd87310f0a014c0f1821d03ee0aa42ca858f04d6413431d8f62a09b01847a485cb00be3b143bd87310f0a014c0f1821d03f20c8c40d83e90bce16ac30f85c7209a162c30284411ea5413600e85950b22196c17d8f02a0970a1c7b15049a08a3cf2823c26d1e620e1c78150458b26163420b84251e92337c0308410a087170c7b085ab0b2a164c2c8858d18260c847ec8df1042e08bc10e831d009e03bc66f8ec505fa0bec798805f066e08441c4802d01a207440c98114a08339c4148803b03c216ac2ca859107ce40fc1908f031be20c7407782fd1e620de41c38ee3011a181c12b878f0e621efc41683f90cf218b281fc30d1ce140f634a8135067d009e0138f49083240bc66f451f9eb2147c24340278b1a009c00d84108fb71f6c42c87bea077036c66f50398b2200940118e71061a0bf4781503784fa0a44771809b1af940d62e28f630c0a0fac73885ab0b22021c0138023064237c42298d7d052240d42278f5f0dba404c41687310fb610e428b8519090e3d6281ac5c51ec618141f585ab098a12fc7af8f590dba14648099001087140ce3ed88590ef540c601e81e504f616fc0f7502f8036004c03e502d8b76010425983f8a057199436a82fca0531a5409a84f0a04f1f6c42c8746a04b05dc05c50238d4221563b0881910a940860e081bf057a1c541a0501f87ae048c340832b0d4240763cf8869109d047e364852c8233047c00a8118a037406c143828518ed406e631828d1951021604d80c8810702140088082a03317dc80bc6a30d521c6a317c5d904760ccc03382128c5718bc2bf862aa02b403c08a50138c0a18b2808c6d30729403e07680eb03a11e3613c90068df7170c2e28ebc85770f7c15d46f98df21c1c37d47418e821e323e6c8170f993ffe7ff878ea01b2114805c8590fb51f2639887c8a01321643c75007800a000430382549dd71b7c31648278192008c08a47f58c0e1814775473b8e761fd239ac735104d1f2e39a87caa00b1f7c42687f28f2b1f8c3ca50038c5a40063ed8fff90b220b27fec79103ed1e1e42d8786856f0f7c15b47e38e7e1f8a3c8c78710b61e427fdc4c31fe93fe66a285c31aa13fde42c87849feb0fbc2004793909a1e4a7f9c0f1097204723aac83f0ea93fc6097813300593fbe098812d00593fb63648feb82c214b27f4c06b04253f9e07782fa9fcb3f947f38365069a28927f3cfe516120d2c51a4fe586be0d1c1ae8a2a9acb0a1c14282731ac93f8e0f482af04cd3f8675b828d1a993f7e0df81c503513f760e081c70351342620b8425084234227edc32d06e53f660f081ee9faf07a42cc82f104293f467ea8fd71fa13f561898fd49faf0c1418b8e5491d70b444754fd19fa23f56184831d1ca53f4e16789b985ca26e27e8ce67061a3bf27e7c06300ce07424e2c2cf05ca27127e6c04b02393f2e24784a11c413f267e48fcb006200d46934fcb9f9231e401d8c609f9300cc01c803f18c5) (ReplayFast.packedGroup 6 0x1a3438d50e78d9e0e5c872c6610e35436e0af90daa1c7018403e50e18da60e6286fc55f0ded437612c829ea1b7096486290d98e220e6286bc6c107054356308826890931b9442487b2a1a71ffc26c50d181fe0522867c0c302260692866c2b7057a191c13650cb87c640dc0a750c99fde0d02298c6d50a61431e20286830256136217ac6cf02c60bd41cd50c584b20aea861c7670ee52196372876f10c943060ac86c3070542fe02f8210a17b176410850bb82c214ba856c64308c9425e836862ca10705ac36a852ea0f7041c0bf505b8e2a13ca828c643080a119a824c7670eb540de3b087b8a04b1014214502182ae1afc80fc46b0a351dae3aa876a90e31cec3e147978f2e1de2437c125029521b6260811890d7016c02e81d0801f003c3bb48698376208a42fc0fb0cce0bf242ec011003a04723c2c04b0f0921661ef908290a700e4812484d86b2407a28fc5b50a3d0b4e16990ac86af0f7c84b434f86ae0d3a165c2e3059520fe0f4905a90330f4c824481787ce41ea405c609206d1ef60e1902088df0114828425583ca095221dc3eb08750cae1eb832a83f3078c0fc41f583c607d20fbc1e303ed07ce0f181f283f7078c0fd443787d610da193c3d7064d0dfe1ea837e855b0f6415642ed83ce0bb21f1c3d307c50fe61f383f887db0fb4237440b87d2102a236c3ed08d914762b6851c88cb15c423247758f7a1dd23ddc7bd0f751e963de87a48ec71ef43b141bb903206ea3b6c8190ed91fb640c87ec8faf206440547af90321f5a3b0c8190ec11e0e3d787828e9f1ebc3a7400f902e003a40ac81710291d3640b874c8fef205c3fb483d907e20f23f5c83f0fd51f5641f87d48fff214c3ff47d390a61f4a424c85f10b9202642f88088f53217c3d4482190d2208239ec8690e79201e43488068ff721a43fd47e790d21f9a3d3c8690f4d1e7e434879e906f20dc4244813906e204a408c84d10211f7e42687de8f3721343cd474b909a1d2a40dc85910351cbe42c872e8fe321643f8470590da1c12433c8710e0920964358704904721bc382482190ce1c122c5c8210b15207e40f858a903b20742c5481b9036162a3bcc8250b151dde411858a83771ddc0dd47758ef206ea3b8c77503751cf63b881ba801f1cf400747378e6e003a399c733001d1cbe397800e870b0f541c2437d87aa0df21c0c3d507010e0e1ea83828a3715b428d44d78ade135a26dc56f09b513662b784d888c715c423144678ae2119a21ac3eb086910e61f5843888670fac219447187da11c27e5c4a91f95423e1ed908e88030fbc200509b83d2426a541c1eb150542461ed9090a13f0fd484f50458b86411283ec60920f9304e3338c12a05b0f9c816473983be1ce281ac061206940ae0f6902a8e7f0f5439f50b98b863fea808c3db20213fb62ab8fec85730f7c15c42bf87be0afa133c1eb04cd09ae0f5826a84d307ac134443f87e610fa7f3c1ed1fcd0cf61ee833c86830f741a0434387ba0d0a240c3f509010e6e1ed839a872b0f6c1ca439387b60e4a109c1e90425083e0f4820e842b07a410a426d83d609b27f1c09f1fc50bde0f682f685f707b417d448987ea1222241c3f5090508360f4820c86770f7419d433f87ba0cfa17fc1ed05fd0be60f682f885fb07b417e426f83d609ba209c3f1082510461f88410881b0fc4206440f87e2103a243c3f5090d42c61f890b0a10b07ac84241ad83da06b281ec3dd207918be0f4862e8ebb214c3ae50b781e204723b9c7730375200e40c88028f43214c3d050b582be068a859c5e10bb21aca858c06b0bc6104a857c0d301a200b2856c2d505ae277a855d0ab092212ac2538e0aa15742ac24f849b1c1942ae70f84b31f3d42a636485570de90d561fa8354a14f075c1d1815502fd4296259849f1f451dbe3de876ea147428c4c582db1335428e16c82e514ed423e365839498e7423c7468db109323a42200c04908012146429885086af0d5c6398a0906a62812639c36b06b22a021abc36d06ae0da45124b09961231cc0bc817b18c131ce645817518e542862ec85f896133204635817719e101ee02f804700f51216384870f0de10d563338484869f0d541a740bb82ba02ec0d1448581f61212541c3f30c3616a21cbc3db072d28ae02f807a8f2f1ebc3cb435586aa0d9c1a88a8286ab2a541aa8b08869f28ac507834f1469427e0788486a13b007403d509b80be084a84cc5e10bba1c6a84bc259072942561688af6a1270fd40788484a1231b2c1cb508fa11e36dc24a8dbaa11f12bc24e8eaca11b0fd42424745902e1d12845c3f10bae1042844c1e90bb2083a1ccc3db0731421e0af81a8a10b186c053826c857b0f7c15e425183ca023412850838572420632486470b51095e0f2808d04ad3ede7db8fa7083e3e527dbc42508323eda83fc03d20f541f60f2809504ad41ee2db83f88f8b205c3e250799a32126c67f50778b2e166436b478f8bc61e3a839c10d02fd416e2e085d9105d412e38987110e1e08241a181cb057d412639083e29dd716d47755047a0121dea822c5c11d29410641787290e3540e635286ab0e3540de04a82548f3b21643ce42cb85960b844dd4fe98b7a16d474a4c1381f61222194c3d70651216e1f8806508251e6643487988ecf217c3b3482f8d8e1b142d4421183d208423c7c1e91fd11e3636485570ded)) (q (ReplayFast.packedGroup 6 0x196c40d4c2596b22e6c8f08c2488bb2d645cd91e117be2f2c616841708b930b65fd8be116da00f4616445d978e11745f04bfb986a2fb65fd8bec85870b0c16c8af496e716b45cd864f0c5209c413c828d04ce2dca61acc3516b20f7c5ef8b6d17c216b48fc8bbb0c0e0a04150864f154e2b0c31482cd187a20ca8fccb5917be193c8fc5205a1de404a8fccbfb178e2d645ef8b9b23c22f2c133827123d62f3c302844f17b6023c2d6862910661d3405b8177083e2e5c5aa90b980be450261ec74d23dd30d65fd8c2d88a22f1a612cbdf1796107c5aa4bfb96b22e6c8f091f897ef0b441728a1e97432d645cd91e1084a106461e4b5997360f741ef908904762d645d08bc1240e2e5a5f6c453178d2e865ac8b9b07ba0f7c844823b17412fae5cd827104ce0a141398bed16e611745fb4ba1a3ea2fac5d0830b17f52fae18a920a9703132c7fa4b5987ba2e6c1ef9089047608f49048b81062e2d625c0d2090b7a0f745cd83df2112085c11d803517023f6418b8bea9703482401a90b90b7a2e6c1ee83df0bb2085400e80110f021f145c0920d07f12e063bf90530f021d3401a85bd17362fb46128b8101b648140594c2588b2111c22b8c35184a30b490bc6dd202542e65cd83dd07be176410a801121721c3438b83dd17360f7c844823b0d6a48562e192138bb217da904cb9b07ba0f7c2ec82150022422411e91e117962d549048bc7217210745eb521187b60f7c901520f977647ac5e7520d8916046a5f6c27104e6099c5f6520b860247d45cf520988322d52903c30323ea2ef2902c08d011e2fb48f58c24a4070a9c14e861104dd2fae138827304ce2faa8eed1f51815099e1ed83dd07be09a48ee8266a4031cd42f851ff87b60f7407782fea3fb21540a551fb85ca0b4457751f997be105c5e551f78022007408d51a5847246928f2c30d17f9083e1ed83dd07be0834107801d23c947d61ed83dd07be47ce17c82f70b32007410a51f1813609ba8f7c08d01652d7e8f083dd07be17242e5821500be2d7a8f6c597042947ae1ed83df23d3186c053826ea3cf182421b51e58b320bfa067c571019e06ea8f1c7f70f0147861ee83df23bf178c0358214a3bb165c00d8214a39f023c8e751db89ba47660308412a3af02543048438a3ab023c05b51d38f8a0fe28e8c7a30ec2052a8e7c7810e9a02da8e6c3db07ba472e07d866705fd472602790b8a36f0f6c1ef91b6976f0f6c1ef90d497372e6c5db50618b5a41828e3c51f238b43bc05b51c3811a02da5f2c02302352e6e5cd830d17c947063a5877ea37f170c7fa51bd8d5e0dca8ddc047235946e637783cca36f026c13351b58efa1cd43bf90530b660a1c32786290b0a17c28d9c4dd212546c626e91af8bae104a8d6c0f102352e6e1ed83dd22620c845cd51ab809e3fd28d4c5c30801469e1ee8370a34b0f741ef805f0419468e1d98818a3431e7c3d8519f8b32104423f519d83d607a415c447f88fe13d2872c66521c91f5e01690af0fad466e15d82bd04ba08042d4519982d61b5429651978e521ad28cac72d0d69464e2ae91918e5a46228c7c1550d820e028c6c55f0e5618f41e186f6a3171a4c1a1518983be15f28c3c72d230b15642be48258d0604ac19547a98f522092432c3ad10c9460e8c18235044e39d28c1cce30452325a8c0cab122ff0d640918681065545f614682871aa145ee14682871a8145e66c182851ced45de75e82851b493f8634d869f1ecd36867f08287050a36828bac13509e945ce0918125155d03d607c80f503a145c60248080a2df0a3475d516d83b60ecc390835d07c545ae1ed815f03a145a60af8398a1eb01cc87a50f39fae43ca867c567219e44e40165125825644928b3c193201d45968988fd0a2c71ea43d951618c2209aa8afc3c70c7a457606382a6a2b7158c0ef90868bff055c29b90728bfb17f42c685fea2b3034c10382bca2af011406440d988e613c206bc15507aa075406c817d01ae036c3b8875d028d03663b487650eba1cf406c8146a287450c0b282f6a2ab01540fc5153856e072c1a1515180e6053a8a1c1ad22860be28a7c61904d9453608281d302fd452e35f86e4a293053c3b087a2a28f446c0bf502b85fa40ac333852ca28b1c3c3478695212614b28a1c6650a594506023807ca27f0b744f0513d90d601f289dc0c70782421a89cc15b0222069289bc18910d544d6175873ea2670bac1c048678256219a898c0ef05ed44be09a84f290cf15bc1ea868305d60ca43d28866a25b122426747038fce1fec3818466a25742bc15e512987ea0fcc29551278e220af2892c683065110f621e81690a5d05c63aa817101bd448e023807d2243007408a5049a09205f2869d0d30fd1447e3ba87eea23b1c243859114a2371db43d6486582aa1b044328180a2331d743b85117809603223ebc25b057514761c1851d0fae1eb2889c1fd05720adc38a9112a22b07f415e911383960d02888c74f0f8d439e1ed90e6a21f011c435802ca21b38042598f6aa217177c209510982c215340d45107808e4416077811aa20715847ee51018eda1ee287fc561210d43f6009811aa1f71c4486250f9840e0bbc01650d782aa435a87bc15b02ba00b286bc3ad21ad43d6091814e8e071c0c26c50f3866e0bea878c15b0222069a877c74f106943b639586cb0ded43ae3f38464a1d3) (ReplayFast.packedGroup 6 0x4a5636f8ade872b1c441ca83970562028c13552938e221c2c86f5291803a0bfa919d0a31526264c16e8a74a30f144c8c347d7a33a1f5a8cdd081233543e60f690f8a36b16d49194b9b80822e6a8bec229236943ce03390f2a2ef45f48bb50f583b243d293bc5d324ed497e07b925e841f00ec107528f807a0fe2944c5b72025436e1e090daa04314dc810428185024a22936c13124d9419601a906497a7010c5e9447f8d1a11fa8c7c3ad231d46ce25c91b2a31b1b2c8c6510983be442283fc3e720fd202e0f2880aa327144c8c9528d87960f440af839aa517460c1128233194d4a26046860704a94a1e023811aa25f1a5489752858ba6175438d52838d020ca2940c09b012e0aea93fc59b0b2617da93ec069081d49ee0e281bf0349467e00e812f233d49e6309843ea4ef182c2e085a8a4eb08fc04152738bb61042938c7190e2a04cc279926f80ca0742936c203068149ae08d81a4a4d312b42598e2aa4cf17340fb4ddd861a0c846ee4de5861a0c846f25265861a3c3a931cf9b0dba3e5a930c2190009497e0e4925da1ca0bf2456c1db029522ae45588ad0b51496e0eb81dd03b6257a92cc8110fe5495e92b810d020a28c292bc9fd0216299a92ac46b0a6e3882929c0cd0c86119a129c03b044e036c107825300f1494604d826ca49f1c2c38886f0a49b1ca4358524b8336026c14a9116a493017c03e4c3d8a3230f400347cd8f9a1e02923c0ef023949160cd9116a487007417d522180924882920c44b0c3948fe11c909aa47b026c1354fcd83363f328b8c05f22e148ee19682f8a473067c08c523786ba48d60a59037a06e0f8a919c6dd0cf548c633b8b48a45f008c08e522d81de0452915c03b0b660a141148fd8a4531a7456250658b664192913c5b31fb14896308826ca23f447c23247778eb21fec26c400d8a320fac00387e10fc61cec3bb800d08e1488e0239221847228aa90fc04f243b17147fa521b8c2218fa90cc0ef05f9483e3ed8816a41b00542c88ff4a41712dc20041ef850207ba904c59f0911481e053861b087d47fe1c383caa3f30e1c1e451eb8c7a1bc25c7c043171d47861a18372a3bb013c8e9c4c30235003e0728659001d44d640b911118291cde3a587368f531b0c3d49134a34b0aac0fb517581e2120a609c3f51825456e030840ea0071cac2b191889faf0cb47eb82fa98bb01640fb4c598bb23032624cc49061a0c3c63c4c4998fa0c8464a4c3d8b0e11c261ac387065a0bda618c38704d930b63648528984b16641094c15811e02ca21bc08f0c0a10da12bc6070502095a606c32d04251cce3c3873298171a548ba4c03811e1814801843697eb0f148ad4bd3807600d46364bbb90e20fe25cfc2191fb1208e02185bf07f1197622f824f061a0c845cf40e981d2197423840cf819e208a5cbc6070c592d7e35785f695f71eec42b445f849e117c5de83091789128602290e288bf093c5de8bc717ea2f4c074865d16da12841ed8afb236e0f2c1e48bbb03422d7c22f8be096bf1c4c386861f0de12bee5de8b5f17822fd45b68afb061e2e5a57dc29b09420f6c025819b079a1b645f085b7177a2f4c32e87130e1a1c5c33486f110da0f9c0e6870d07ba1c5c2788371022a0dcc0158029003a1a5c358867b0be617d441b8afb0b512fd65b6871307b61c341878b970096066c07883c9079a047414d84bd0de1128624d84a117a52da62598b968943122c2508bdb034212cc5cb80f11f99128625784a1172e2f5c025819b1fe52d7e1828bbc96331d043e3424f96be2da41278b6c95f700140f186010b2e162c20985d11795117e22f844d17b62f3c04a86090a3211c48028438849f47345e383db07ba0f7c17b913105f2008c5cb859f04de2eec5fa824f079a0f2c0d0829b18062f6c36e8be0849f2f4c5e38b97093a1c4c1ed870d07be1b6460183c903423fb45ed84cf0de211345e7851916322bec1278ace980709c414d8be10c0e300c419862c97eb2e5c18f8bc4973b3fdc0fb4b6996be16ec5e34b5f8b7a2d7c5fd8b9d06422da25cec32107b60f745ce82f8975721c41f64b9da39a2eac24d859f17ea2e740218005043209cc5c74c038f8a40b25c7cb8f1fb130062e085f697fb008c17b4bfb87b60f748984bf587b60f7c8f84beb83e209025d1c06122812e86022807c973712741fc4b8fa3a61e025afc3db07ba44c45acc3211745083e1488fd883df181c28f4005973647d40024007811e146421c4005841e001c5cd91e11802001420b8bfc800b2e3c1078b5f000a001c2d98b5908a211047ec8c0d18061dfc327860503dd2e3e1078005008600ec5fe845316ed2d96836862896bf001c114800496b30fdc002828717d5083e1868004800f2d645cd8007234a3054002830123b9001e5ac8b6517ea114c5ac800718ba2d945ac8ba108a230c2003cb59171e00145b280350b720a440038b5f1892023c107877b0f021dfc805874d20a610e405b862d0a7231642278bf5974230c2107cb59000a0a442dc8b9b006a3f6410b820f17db0c346054b5f96b200145c782910b722d9401a91eb17ea2d7c5b9c2271fb12d7e04687810e9a117606d80b2800f181c3028bf523d63122002cb5917be117400286070c0a483a002cb9b184a0f741ef805f042a16645fd8bed16da00e45cb91ff177a11740378b5f0b5a001c0028b73105a))) (q (q (ReplayFast.packedGroup 6 0xe2407981d0a5a71c4438586770ce64ad44d08a7aa5a3026c15b52cf8382065c04282b6955f04940918511155d4b3634192cb880a1362964c3450e161c5491986b106de4b14963ca1305ca258a962c4f700e6269c4d181db07c6048c3da85130eba26ac085814aa587053c090812306822ac28c0c1f103fa4602960c5ef14ed4afe33b867315a2268456f52bd95be4aee2af86f0a5730d9450c52b783360462957c7110e1619cc9578a7aa56b26ac1728abca567107c2128f9aa55f115c37852959e8610946725233958a44d617289b2954b2b543398ad2904f066c4134a73804603224d0c5650de11bee37d82d1059e269a37dcaa505ca2682371c0f509110dee1bd82e50cf226aa1bdc679157901c62c787110e161b8c1bd80710df60a2c13c90bf1d0a399c722809b0de609ac1588e31043e4adc53991350bea4aa289ac28b04f239142c790bf013609ac1588e31043e1c4438586f3256929ce54985f5254d1bee38586e306f601c438886fb14e61bcc94a4a738e161c4474286f315be44d453b85f514e544d6733835b15851bee38587110df61bcc36f8a7a94ab07f41a046fb8e1601c43888e851cce1bcc89a86fb158e17d452a51358b8639e489a85f524661b7474182e5255d2b861b28a1294ab0d7c57040b98216295205ac74d182901c6388870b0de601c4145929500e21b7c14587110e161bcc53d40018172000405a40718e221c2c3798e8500e242fc95b92b3166e0b644fb52b785b60b7431289e2a56b2a8c959c6dd08ae3a0a949c06121150b5616c82d5152501c62e18e7900e208fc2fa9292a563106473d529399321634949842308323a0473d840d09ba39fc24d850d15a94a4e64c86dd1d064a4c957c9b30ce215644d5529381b6115c6a1407180e21bec56f4071a52629dc50c89b100e2020c64c52ad85be26c2949c5c31cf244d694986dd1d0619e422b84431a8639f401e9134a53b4a4c4d382e113154a4e17182e514e929ee56389b585ca26d2539c67315b91bee53d82e313690dee743837b062639da1bdce870e221c2c379837b0df60b6c53946fb9d0e29cc74382dd0df50dee3718e8706f63af42fa87110e161bcc949929d15be1b8433c83b91d762b442b38a56a53b1b8c74387110e161bcc1bd8ebd0bea4a4c172929ca557163c2c6864a90a31a0432986a110a220ea94ec9b513661b841dc86711d7625f42ae89aaa5272b1c919c67315891bee1de89e286f71c4438586f31d0e0dec53982d724650dee388870b0de61b8c1bd8a77143226c4038808319510dee743837b05c20ecc53d437b8df63a5475e8e8706f638fc53a8221195217f435792299d6e105494e437b94ea0dec2fe86af2147108c75b46e38b1e179c37192290c9e4a4c1458279217e399c722809b046609ac158824321462a4a954c35f06ba2912953cb370ce62cd2952ca9315420dac50652938c9e2b0c9518e6707664a4c56f52a386ba2862950c2cd154d48a637185e70b1e48a474390bf1cee09d411983e11ca2026c13582b104862a4c16e8992a4531b8c7438e7707c248a294fc4171d2948a673b85e70e161c543599228a52f0ac43254ab9a52e0ecc1cf8ab8a52f2ad41d58ac6a1bf2b141ae8a1a9fff437c53b43958b22163c2c68711072a0cb417d801d02c608541588398956f3ffc55b507d8cf219dc5704fff873e2b0a726c061082128ae568867915bd1b8e2f3858f14561b8c726828b04f242fc7228453013639e413582b1253e0912726c6e31456179c2c790bf1d0e114c13a8e951ca2026c13582b1254529ce1de83af166d1b8e5158fff0dc6193c53987110e161bdc94a4a738abe4a62371c5e70dc6113c53946e38dc63ffc6a985e70e221c2c37b8ebb02f63934122907d07fe0fec3708a5915aa06ac24b91ad1d6141f69508e949c9b08e465480db0dc226d2371cfff042e163c388870b08ae114c22386f7254a193c94b8adf06f21b8c7488ea70c0a418441690091fee41f42128e4d194a026c11c826b1c760aa4933903500b23a72952c4530bce29ce74a8a7325470914950c417253b40d47504a73847229ca94dc41f1d413ffe2f387110e164a6c743864f1a864a74122929f1cf2113c3798ffea53f40d420b8e7aa53b08e464c80db13614a6e388870b08ae1bdc743864f1fff2b7c36e8e82945728ac7ff90bfa17e0a2c1448d52a17f350c1468e869fff163c7ff828b04ea394404d826b05624a827ffce8704f2391404d826b05624a7c7184a2b8e221c2c5158fff217e088c71f86f30c9e4a5285fc5e714ee193c85f85c6a1bf17ac53c50bf8e221c2c22786f31d761b8453d4fffa53628ae388870b1ffe437c5154c0d9d2a29ce2128ca8945716442c7858d145608d41bd864f253a4a5a1bdc58f0b1a32a402f90bf181a0ac41ca8e651ca24a5c1bd82e1156928ae5158a770c9e354c5398ca901b6262a539c58f0b1a017c85f8c0d05620e547328e5106f629ca7ffca2b0b1a3a1c6a1864f14ee08d464c90bf05520ac4722860705023ffc8304a2b8e221c2c22b86f714564a6c950864f14ee2b7c11186e31c754a8671f929f844648ca94dce871c62193c1118a7694571c4438584570dee16442c7858d14564a6c94ec39524870cb49218c0ca5374a5c2f6923294573a1c3278a77046a32640228a2aa5332b7c1d98ac2a52f2b7c55b83a51585) (ReplayFast.packedGroup 6 0x40cc21c4183830606bc0c241b18a1a1ce20a8c30b19a105360a881b102994a7620b8d9aa52b34dc3278d38836b06d40bf523d8cfe049403985eb204935c61868d70a4530a0c14382851b19189616a929d25550b1620880d3056d06e6035927280e306e491e80710c4a0b1494a8bc30b260b0415887990566090c94992c9245215ec2b992ea879f0e1c1e752eb8e32493c1e883cb034a098c97952bda5f201f295dcb1105b60b747fc834d139148f603892db058944fe16d82dd13b53fe616d913e9c9309e47214d098e4a432a162c62503720b1468449cf939e0d941a68966939f273c1a589769a13163416a82410496179c2e1901b25e24b2420c8ff925d52c465888365069a28a2588cb1106962912162c6250372163c2c692950482092c2e192f1058a48f468442c58b1a4bc42e182b11a110b0616082db05ba0b144dd436d86da28ca723c067042534266848e4708323922648c231043e324294ac2d5037130366068ebc947313fc2828a389ecf4a547b352299b42179c9144bc397864aea312c62524ea4af2914d229082a3fe61468ff8a5ff3aec7588c3d1d55432e0ed90caa5af016493352c3861e36a272ccdb3061e396295ec625258601c495e81b89c8f391c74a4e499c9209e475052bda06a08e42c792db259245dc96b841b00923684817807d25f209ac95e82c0a5f31c643cc92f78af621aa974c09925fd4b9622b857ca5c727d416c8b34a5bf4b3c74a52dba05e011497f902f0e3244f6022846f22794b5e9649177082e4a7c967c28d1a894b266a382d7851a3a8216ac2d705a94b0e04186249c8f09e472352bf8aa61bc2938c06b0421428e6488223194d18960dc80710c4a4afa822cca3044238e2312c625208a49c411d85c30bce163416090a325da0a34845862700224b3c80d8da108463fe295fc0710372189493882450b1a4b0a938c62505a9392e75b82791c95189616e82db208a49c485186250cae278a16bc2d705ba0b6c4c95045a57e1abc82292c913ea195c968c67313ed4b2695f86af208a195c16c92a6a0471a0481190f4a57f41142c692bf048a4b0e97882c10562393a95fd04505a94a6e33c8a9a9c9f342494d82791c9e107c72450458b1e163432592710d5e17f411d82db05ba15ec32b89e30c4a4112938c58d24e14af68bb864f2577394413b8d52a4e30b5c16282dd05b6264c4dd824525e20ac494d864f04f2393a918c0d125a134266548c9384f2324a5e1c28d04f234f2587c72503b64ba257dc1db15530f8c57d86a094ef1c4438589a0942304940918b0e91c319cc91848dd9a3a342467e4799838e4b7c15b46db80d21394209469987120bf2161c07320f10b0616189df0582270a313d2710c4e1a6216ac2d505a6266a34cc7190826216c00d92f88caf1c4438592ba8c4f1c6427292730036034c97b42ada4d238420dcc07114222aa456192bd14ee01bc1ce8715257e2b740dc823d14321c940ed836b0a160f8c3da875d258506e653b92bd257e2b740378243143207c439283d311ba23841ce85ab0c82076c1b5850b07c639dc5e18e750f6a1ec42f4875d0f421e640a7918103722a9c15686070d32208436d86572086189a95fc70b0e2a17d435952bd810629de2c68a77049609042fa85c315ba4ae497892e094ef2b0c53b8a1906ce01dc64b4aa9942201c455492bf073a2b0c95e8add00de286439283450e221c2c0ed850b07c61ed43ae8151021604145688a570ce62b7c2b486f0a57b08fc03783450e221c2c38a836f1562286409181db0d6213dc0a7875d0f6a468c95e52bf81062aa2956c681024621a2554ca11255a2aa42fa92bf15b92aa650892ad048a2aa42c7858d06e607f43254aa99432163c2c6864b048a07fc9398acb136201cc5548ca6a55b2844955cac3255a29da554cc9d080a106c56b85111945284603892c915524b6c2c88715253a17d411e92e514222acc8898341067a0e1c09682fc95534b2496d929d0bea090455492aa95674b5c5598347158929d61ae8a74a5c339a49718c96a53f3af494f8ea0a5b74b6c9709303a602090a554cfe503fa2846508836515514c0637d92c703fa0d2c1ae8aaaa5b74b84980836125b54c0653a835d25b54bfe0c680c8904f012c4135045a08a32a420c92fb1d414bf682a8816a5f71c64845801b01a64be603492f7a19a416415b5271a4e6103400d80d324e243341c682b68f231e440fb5229a4524112976d2ed25ee326c20a8c9ca5ef10742118e88a14741148518ca8a5934b2403852f589160462979d00f221d4bc60358410a5934b2494e823f25df171c22783fb249e0dee1bd8a7aa5934a7496492d38bea4b4c91952c9873a1bec94e824503fe49cc94d864f0ca2329c74f84191d260fec964867725694a6e75e929b1951284650982cf14214bb66518e8f08323a6a975d2ed1d294b962e18e69255640d4735841525d639c2955c5c31cd2090464b92e525554096202902509b21fec3e84aa995522b12976c24119521064750806b21154bae73b85731ce6493c36e8a7aa5d345fc8d083e2a5cf194427b884d24654b960ff908b25c710647354ad395a60dac55e4aa9859e2aa2970ce770c9e39d2428cac515561c8c42852df871a028c86652dd871a09b295fc7110e164afa96dca0305c2284a96cc365258d4b5e1a6835f15554b5638c82fb05f2)) (q (ReplayFast.packedGroup 6 0x108c20c8da11b3615ec31341278b1e16343259177048a39346cd86510836012495e8da08123163c2c6864b055201c431284030122085c2d586410e2a26c45658571019a049c2f385c30bea2b7432b8adf0e3a07d4037823f047a393456183d303ba094c173820f0efe414c31486050c0611943f587050d0219fc5588ad706a704d41a042e780de033455d80df0ea21f9c23284670c0a317482b862884a7085c32082e700763f643bd87811fee1f141298c5d0852119c3f387d085cf4ae46c141f58bea2b7438e85c3019a0aa410b85ab0c822f4c7ec877f0f36414c17381dd03ea09041a283530c52181423287ef0f761b7c40c435383ba2f4c7ec87810f8a1dec7fb80cd04a6317423387ef0f76468a0fac5f515ba179c0f881fd0ea62ac2093c0710c4a100c04889b1159603342c7858d0c960aa410b85ab0c82049c77781f500de0d4c12183451432076439a820f0efe1e6c82982e70c5618a436c860508ca1fbc3dd929910311cd60ec80cd01be2b0c3aa87b722da195c56f4353842e0aa477785710e16190438a82b103fa08e455883d715860d4c107877f20a618ac31487210c0a180c23287eb0e0a1a043418add15ae188628886b886a708e49518d5c83eb085c2d5858d048a0ac49788129041e036c3bf8cc1197a414c83084170c0a32ec2208cbe825331946b0841f1ac5049e04889b11596163c2c6864b0552085c2d5884d1c9a049c121812900763f643bd8ff703ea1de47df41f5868a26c410b8641143207d41a9862083eb033420b84211dae119c2e681f50fd21d7487a412982520d4e1fd86571455049e15482170b56190415881fd04722ac45618d1500763f643bd877d024e1cd47728efb1de60d4c6adc5cb0be1345638587151b060d4c3598adc909b0aa410b85ab0b1a091415892f12592036c68a8cc28c433e6c3108fac8fa7130491c477998ba3b6a310d2d71da50946391884c8123024412882db05ba276414282870b1a39346cd840513ba18848bb866b847e0c5c6c146218bd6106c7fc85111b4109464d48091042e07842d5858d1c9a094497785c3047e17d411e92330fa6083c3c087830f8a3bdc2038d5b07d2188433587789def195c53d8671256a41fc2ac92628fa71bec4d482a90fa610242038abb03ee3fdc3bd8fd925b2010c6ba4abb862e35523e9d2d91aed1ebe024924884a316340488e4d00de085c2d586410f5e179c2e1823f0bea08f491987230ca620ec3e9842904a23fdc3bd8fd925b200ec6c142518df626a41548abb00763f643c087c504a23bda214cf4f0d3e10a277bc2531ab7195c53d4abb9ab609446cd47af8b1a0244726806f0b56171c1fb80490f5e0fec55d4b9d973a1dea55dc9a9042e2aec7fb877b1fb200fc01d92951b4b4a1c65bc01d00f92aee11c86fb0552085c55d92b504721bec1548217258e01f40858053003a499c08d8dcc8f5f1c2c32087150d6648cc39185eb1fc2194c21587af10812aee7df8edb04a3102420381f6825340d43284127a01200ec7ec87810e9a0f5c2b881e11016023412891c323de09540aa81d5019a162488f812702521cba328cda5253a3652048c091050e359414282c12452406c15882450b86365421184191b42366c2bd92fa81234b4c04842539da619c41fc40918b561bec65b864f0ca2092c12281f103fe49cc0fe930d05620d1410b80911ac6330477880db00ae10744d3930504a63bdc1d892c525cd024632782450df60ad415881fd0552085c2c885ab0e224aac36c8091134e47bc1d98d8b07a20f2c0ef815f25aa0e6a048c2170df60aa4327824503fa4c344d48641258e033430383d7024601cc0ec8c750122411c10749a995760b944d452a785ca2aec9538abe996f0aa410b824503e20ac40ff9273259234549758cb69a2b00ec7ec877b201247bc06d8d251a1e105c4058d0308823452964cda518ee107c6cd4cb799860ac465b52af86420532955c607106a18b2953c40524a5401e6928fad08323efa777c6070c5220d6416883520121e0c8038fd8812315c440582550122447a201c62500e2100c16092c925b60b041398287254e092c12085c3056207fc6618eef24e64aaa953c273050e0b0422992af048a17d432b92e3254e0b6496852c988060b040388273050e189416d82dd25b61634229931504820ac4964531588a64abc12285f50cae2784989c67313c54abe11d82b11df6330c2128eee8807189420192af158626c41668aa725b74c4c96d4c5d8ba2317296dc0450b221c4438a92db00fa40bc00e805b03fe49b48ab90cd02be0bec1cb53138472011403e902f00b601748ab90cd03be45aa201c625255e2b0c4d882cd154e100c12582410bce17d40f881fd15ba2ac43928753a61e2862201c9b11586077450c834513622b2c06680ab0c8201cc06f87530ea21d743f384670806101456b931509ee4c4a98ac70b0e2a4b940df84f2a6270534286810b15a14abe31284530b8e17d49579232a62307f41b9530f8a162132986caab05ca268a985c7590dfe0cae3cf832a8d3303dc34c530983ae0ee440c53078cde206a8f7c03b238247ba982c03b000247068e08fd8a5f33cac1858e2ca5e71abc2e34fb99f723e6c20e8fa89f7310642118fb8a5d73bcc20f8efaa5934bc46618eef255710647795033820a051a0a8c151191906be35785fc830b) (q (ReplayFast.packedGroup 6 0xdee33c8a7a81734ad41bd855f0cae2abc08c80b908a238942568e0c955f0dec76d80710c92191c31288d30cae157c388870b0dea26a438a8511155e1abc95a811901720f24953834b26024c34178833ca54f37cc25684511bd52abe38586410e2a1acc1a2836f261a2abc95189a712fa1c9c91a5283877e294a42ac85511593b6e9638edb246546868d092829db7142c76d92c6a5470b9406680e7157d3b6e91987230bd601c4324864711a626a42fb86250e2a2b8433b92b5109e4a8c76d89aca547143495183731ec1213e4278d149db70b940ec8edaa5471434951523583b648d2951c1fd026a40a4950c66706854a760fe929986de090294ac50f23854a2e0fe836f06a548d608283b12469498e0fe8244a4532afc824c2e51359234e82482e511a623542d451c388ea04ce27884ed026610428c1c3f507e213b2412c825189146062a48528a2930c3c72f50d39ec208a473850cb9d3e1064749484f8cfe1fec42786a0a0af17ac96049fb8172285408689faa09321ec43c85a89f5f4a2c11891829f2334147d784251f21411e06a81d09df3027c1354e4b9df2392a073c12b01cd40de09290ca9fc3048c54043b7876e0dac40c40e7880a1a0c0734fbf8f420ca277cc273050e3be265ac229043232d2570c35f15c13ede72682449c7b08d411082271c7935961398cc2978735945e14f9b824a052277bc1610aaa14ba777c55721753b6e55f8ed780e6396239bc737016d3b4e1c382689abb0d141254d098046007406a4cd1826a0d0a632c2271b792a9e37d8ad9083e3122508c12b09ad249691890cc924304140858a6c8173041405c47a987ae1ea2412c2350df71bec632479f8a6a41e23bbc7771a8209cc6ae4777850a09dc72147558ce6267a37dc30f0642398a232cca702a70c34668407180e218920a7c1bd0a5901c641280710df6024e0498a3281cf434c233409385b225d2038c8250df6054c03780710b821c2c38a809305b2076c07386b306de1ac41a284f70a2228440a787590ff627944e692cd13e1039e41286fb01ce142c97140e78126076c41282d90df6054c037858d0e2a4b8c9548e4d13ca39644f880e71a120484279850d0cee27aa073c3b7076a27da057c28305123532049c6fb00e217043858715012613dc28586b11669024e37d882502a601c42e0858d0e161c544ef8e4d1642024c97186b306de1ac42888345160e28443bb8b2e81270b0459089df03b20aa410b806f0c822a9c72c8b2f012244bc2868677165102464ef80cd0ae207644928921160e02441eb812321ea1d643af879f0fce1cf43aa928308ca119c073809301be102462e80af0e652a9e1a28359048607f458348258df62b0c0a980710b8216344d882cd154e39344128a18907711542be48258e161c5441284f70a161ac456e482595961c2c38a88250d660dbc3588511068a2ac45578ad70eef43d420286830eed20965658ac303ba01bc56e836b104a090c1b98e5915ae20ec8974e59824a3454421d069029d20ee286867715a120062ad84d08df718940a9806f00e21704385871510020b6c17289a90df648cc359836f0d6214441a2930d09ee26b40d992c68df720040a9807100de1c9c30f864105b617ac32988430f7620ec3ae92c70df6076c285814d063e0f8a400c15300de01c42e0870b0e2a2004359836f0d6214441a284f71cb20b744ec896b139206cc4ee4e59a58e26a498681b3157d20062c681531c9a01c431b8801258e214616e896a9003200416e93131ff1200630f8641134e48cc53d87230bd6142c32988410fda4a9c37d88510ce244bc28692b48df717041a2930289b30b0437d41b38246101434184d9100220143f5876320a206cc0a74ddd9c1a385420b8e269ac7008c0ae926a82a7054c3124d158a1604946b14abb82464a0a1dac7110e160e741da86f50ac6261a0a9cd1502a601c42e0870b0e2a2aec3588ddd05b2144c31b89eb0cf227da6eec5c10e2a1c2c35885130c6e2ca433c8b368123277c5838a3300e6048c8bf81d90121358e2028d618cfe136268ac1530f6e01c42e0824503fa0b6c16e89c905b60b742e0824503e21c2c38a863713c634547fc86b10a2619e489f4d1584a225aa65fc123029531966f28dbc95b3377472c42e783a641240a541538f6e01c42e0824503fa07c412583450e161c540a989b115862ac40ee8ad90d62286417384f7024601cc865930b029d0cae195875895b31704122824b15ba26c41a28a19104b07f455891810a161e8c3b090f482a71edc03885c1048a07f415881f104960d143858715261a2aec35892c709ee048c0a982e50a2626ac08588ad0eb21e7c41285111359054e09184f707ae26a42b881f10e22269c06681d90a264ad4085814b0eb21e7c39e832702a60ba4175839b15692aee3db80710b822ade12281fd06e6092a515c54b0a5d23762ad857c909b3edc46e42518bd6142c12847b785821bec3cdc9b125422b0a3bcc425083e3a22038c59500e11d4e3cc81d08e6b403c09b466b8d020d643504651a232052a313c1db020a0ec481b814c885303dc0e844038a022b621cad31104890b9e1ce8395156d094e2e8840a83eb05ac0b18486824f02342c282548123142c8a4407180e21894201858f0b1a192c04882871aca0a1491482b1024e19ac2c681270b8636542c7864b2036) (ReplayFast.packedGroup 6 0x47be13d91eea66f09640af83c10731446e12c83c3053d1cfe07886688bff0ea439f911b0bfd4cd61e3878ca64300740b6530b8832364252fd30114be0efc9855301a6420b9498053338a9e1bc287ac50b21e94c962859324a66307ac14e532f877e278a996c85f18154c9e02c81f8a63747a4150456b878e1c44385856b263543fe0ef90fea0f714ec83d52358a0648d2977d32713060eb44e949b7a5de26da995c3a9075629aa994c24b06660912993c3a507722602992c07302994c8e2ad86f4a63f0244975863d0cad47ee8fd931f16514c760ed81d313054bae4e2931d25d619cc990d301059a2c0a98fc2cd15f94c7698e89c4a5f74bec4ed531d8ce6425297dc9eb059e26f284ad09513c518e631c85a8a5df4bec17292eea63718f437b5319808a49223b5c76b01bd4c5e0778ed6a62b0b3c4bf531381de4c460638ed6a61b03ec24352fba5f62c1a985ca6926070b4452d5301966e0b4457c425380b2094a4dbc9c9136e273297dc2d115c526261d983b113114bc62ac84ce9107224c1678882a5df0b3457249b7859e26da975c2e505a24b9e3398af8a12b271c16789f697ef271428589649553075c5544aff95fe2fdc4df4aff95fe0b441668b2e95ff2bc41728afe97ef277416789f0938b2fdc4e28b35059a2c024e2c9c521292fde97389f492cb4bac5fb896b059e2592975ca3312ea0b345104aa987622aa2973c9c513c14b8e07884c6a5b733bc06d8d88a5b306a426081a2a0bb3d2482e8f60a5af1c64214c0f308514b5639383e2a5a70cfc11c8342a5a31c941f1432782460c9a966cdbf061e3992951d2a3162a0ea45344de7861a379a554c72515512bee3928afaa59711dc27840e381c61cba7dccfb91a3d4b262e8800ca58b0c347884b41968210842138ce696833dbc2118cf294833e1c7b5842519dd28e651c85010a16141c5a04a39947228f427c8a40a583185413752bd8bb61032036c01f003600441018fef00d94ae659b8a69075a2c5277ecde9061e3bf295ac9290ce624ba532c39f07620ecc53252ab85420a9c1e0826ea46b049491a52a983d60a82953c5c110094a8e1d8839f14c5297e95182cf07620ecc52f52a387620ecc53850598bd634847dd84191f55026604c809703a11d4e38c82b105661d4a169c71905a63be482c52a18022004c06a517381ee0e2417b4f2780ca104277dc01505ed35966b28ca89de718541354e4f81e23f32661ce4f04e60a1c77d8ef3083e330a590c0a303a127961868f2693b3131c428c0f10229213e2128c708123024416080b8876f19cc58143b59b5209e46df42d38c2a09a2048c0b90122024c04880b905b62142048c3b7109e192405c80710e2a4b8c8b991a321020d9404882d903b61c944f282d313520ed44f883e31a2a200c3dc42d3909e02e4971809105b227ac33b92e2812302e428587150c4a01c48d1917321020d9416986490552190459089df00e62abc0488b2f03fa04d43d2834308220bc4470c01b01a643321dbc071109e192405c871525c645cc8d1908111c20b640ed89e513ee0edc3da87ff1a2a27c44d4867113d5238638a80b9109e4b8c03891a322e642041b286491642277c47089a9155e2cba470c84f01722384971484f81720b7416d864900e21c547fc917323462764391908106ca4a844d4850b0bd6213c4ee52a181723fe405c82db05ba19dc4ed51fd8cfe04948fe86a0a52b25dc3398978a5170a1c1428d38a2f709e47225179a2f645e2914c28704e637528e1c87f06b221d28d1d1a311260b6449151a385b60b744415173a2e6249c16c8894a2e70b6c16e8884a2a707ac0f481ed22a5449600f8410a1fb075c1d883e2903307a412047e9844e32ca3cdc5990b3e192a05cc7e901721e6a0dac10703b60ee429d88190f6a1ee43ae876d0369294693984f484230ec41cf8a5082630cfc19e813104214096288912e9db715cc7014ed78096045270ac60b0c7d29ee2b381aa934b07a40f6833c836b06d40a545f98ba617e2471cdf10ae637ca402c5d30bed1fa626c80b9817201c431287e9143226c446f88e321022b2c324870b0e2a201456e8513134a46543588ad706de179c0928ab10d0601cc2809024900b26c456588df11c642044028a7b15ae2abe28181d91dad29ee3248715135314348e149a58e2a4a523f4c0b913622b4450c80b9158607743f48acb02160d744d28ad7024a13f40a587590eba1fec3da91a315be400c52b92350dfe4b2a4d2c0b90c4a269456187150fd201c446f88e321020d7408581dd15960334324928b1562048c4d48507029526a61e98715159615c43ac875d0e7a1ed48d18adf2006295c0ab8adb08fa04ca3f4c0b91596033432084f7143207644d2851115ae01cc202812508ce1fa43ae810b0291269605c867715b9234e2af86f4900b0dac56147a5826a4a8460540b99db602e428986250c8e192403887151352234c8ca834506de4a54963930d22e6103491486830a0210149658e9b100a0c343d291248f53285427c8a1681734b1c05c850725690dee7068e1508323222179c35d246902e696386251db64ad403886490c8e234c4d487110e16190438a80b903be15842be851106f6195c37a8459088a0e741e28eef0f524c340fe836f22260cf41a0826d05e643f493d47a9a45215c49518683134e26944d787270f51))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4415c4a2994520d7458354138946383a13cc5df0d12104a12ac2790556181c933800904a92e765ce8964a823414c315540f8d1213c2a04c4ab1c21500e15e8e1580e2385257ac61128110b2e2cf9402858f0b2c1638af48593070415e42c785920b1c4ef4af593860b7c57a504fa09e3b12a06c69b1ce9502e153809b053d50269128269013e0af2a03c233044a3ad26b0c85f2079210e281812510863582a02c611053249424c5d405131601dc4b1540580ea01cc5014cd18d2a3342a01c25d10b150062ad872b0af94e869d090b0a7ff16642c885f6a7fb084c84480630575020602f823d01014cb6186831d064237628dcc1fd057906060aa83ad03012a5e996903c933f46e44cf82e5152d46e617082e313c50a061558280a2c729949958a60980b12b49474bd7833e46e25d6cbd707b60f74190830d175a44c4602437da2c60df29fdc457054d4fe687282fe88f704d434a903d068607f41bb416582ca11ec29553f7a01e046a9fac23d254e0af29f9c3d702461dd29f8c00504422d529f7c6cb0e562fd41e284590ded1c063808380a6b74ef48974b21813e2c82888c68b0d713d669a9935a9687190c0734a458be617d42d447358e6a0742521d11100010db679e8f59093a37c21b4c36906d90d9e5228367166928fe51f84fb0a12290a51fcb430a0628fa9f6c5970b1e17da9d0d0290f1d2156345833e8e671c940928855274107de39981f6a3cb00e40ba80b696cb16e45b2820e816b02d43c04bc78046004c08a4b59978e2d641ed83dd22624792319c6330de52e761a589b691bb08f48b844718cb211c23c8c79104a920265ce8fd88ffb28340828a4e8a37144c46e44d78dfe1bf423584d70a3620243fe53eb87be192438d4c6798ce0c3463150238bae10320b4c16920454fa611e85fca7cf175c8ec502382ca00b223ec47d0d1a04ca80ec3592045212642483e2957744041f1453182d614c22a9c5530a5119ae335901d15751b3636686d10b514f960398626a7c74edc240522f802648ba9f0c04921c54f7e02784bf1fe94f762568c548c1305dc3f0843b902614fa026c04d1fe902562b8856d012a182421d53db8fca1e0c91553c7a79a4f1c9e853d98d121ac29ebc28f1dd54f5633c8c02a62f066c98b53cb8ae215b49e553d18ada4f429e9c56d0ade196423652598ada15bc32c849727a6496423653d38ada1b7424b853ca79f15b42b7849b0cb24f3c40b53d18dba14f29e7c87108d94f362b8856d0c0a10ca9e5c08f08694f260bb853ea78f402c4074b9f837e13ba21cc60508711e5e2df8b9e83cb07943cb53c587ba1a2c38d50238a16408a9dec06b278d432e34486b29ddb3f3c10a4ee9a77a0c841868dda99773ba4776841f19751de69e2877921954f1e2f1841082a74f141148152a78b329c64d841719394f0e37d841b15b14f0634884f2a77f107456c514f871e453a9decdb1061e395a9d6d3ad05714eee87282f8a773333466584151991451e0aa914721ad4ede331865f0e354ed6346871b0cc613d29d9c4971d194ec624d8eaca75f12b42598dbaa75b034413653ab8bb2084a9d4c23901054e9e11d90a0a74b1b2c1cd53a38222044c8575069820e13f40a5906909ad18e634386850b5118ce3198638a74319fc28186a0a5871a2428786b0a04f305481384369ac304942818d60a2a307648a8503f8e521bc269fcd27061e34fa720d2c31c813c0e81f8f02a73f0694055865ca5f71a242794543a6ca150a313c35d0c4d29fe02691be859f0b3c53f899b059a2a4a8fdd1fb25f54e7620692bd2737177c38d5399a50a17da9cbd2130bf94e562ec8240a6374c6c2304a7d8cb20032167ca7d05ca0b3c4c64a7d94fa0b444c95393a1624af415e5391a33a00b4857805f05794e3e85282ac933b2a544ce82e515414e362c68ff4a7170194207538988d610147d853879d3a105c75c5213a426090289fc5d70bed2af689f8abd05ca0b64568513fa27e276a9c2c9f505b22b7289fc9eb05b626aa55ecabd227e2ca2562cac51ff22cd2892c59d22494e0e2cc8f26a70316342cb863e80ff018403f537f8c7a1be29bec60d0c7d4dee2b286f8a6f3031c0d553778bae17ea9bac23b035d4dce113820ea6e31814143906094e3293454b83ad15090e961d28a70a1e703cc87952978c2a4a5a9abc5bf26ad4c760ec931c94571b245154abb86b22aea3d2c6950f49467e346919e841f16e41074eef8d923bba1a9c69506a549c62f1927088ff04bc23f511f8ae2447a6c0cd811aee105c6ba4bab8cb203945d5536f8ba6170c2fd536d8ba6192a9b5c5db1c994da60e2852ca6cf14f49b2c8110f814d8e24d84b31b6d07ee02c81fa8f2f18243cb880aa52f177494b4ee18c0a181c77047a98f5214042838acca6c3176c3254a41968229029afc4ad07f1479e637841718e9428e04a91e69c4312ac25184911c4138f6756849f1b7532d671e8cb521454d7602a80571c654d6e6f5849b1bdd4d6622d86f0a6af16dc2d88ebca6ab16cc2dc85bf1f594d4e259849f1e754d469a88c830936321a9a8c4b3093e33ea9a7c5d3269b17042fd4ef385623bca9a5cdb9027a39c29a4c291212d4d1e6a284191a8d4c36333930ca68b16fc8f75343978602e29a0cd8b05223a1299fc0f509054cf638a85db02664af299dce210936383a99cc4191b31) (ReplayFast.packedGroup 6 0x191406744fb89ee0fc41fa84fb09de06fc28291830e1215f2337c72d0af9173e7df87aa8a13124c7d044fb8a0a13dc2d285930b42166c27d88ab0b9e46443b7894f0a1225022e7c50509ee00ac1f7801907ea173c27d88c30b42166c2c985a51156141401583ef00320fd44a08117020e3f2c707848d891a382a27dc50509ee13ec337886089f7141427b891f0ede249c45484fb1165249e27e8926923f141427b9190913f0b941688181113d1416282855910c3140427c88a88a0b24bc43085590a0a22a2430c4f710c21564282891e92a3033444545058a0e13dc4308505116524be2ac89410b4a164c2d0859b0a0e22aa494c3b9229a44048b6417f83ae055c0bf49278a06251a48fc50b128d2476112821f1c712466345833c922f0604477476b9ee6105c7c34183830607543b5490b8d7623ae010801900f91fa62df8b8e8d770fbc35d83f112391aee1f787e91d1e242c2d2802b0d763cf41b782fb25891aee1f787e91d1e00ac00c88eb1ed6245c6c886bb07de1fa418a8e0c922f0fbc3f48cfd006a242c10b83f11f2a015c1f98f9d050a036c04780b30e92027403c891586ba21fa485c3ef07e2164c2cd85fb109923ae1f0887e8fd3242c1f883ef25da23ac48a87e9122e106465988a51fee1dec3cb8287050a3ee422c8c70922f0fbc1f892ed123e246448b491f87e20fbc48ed27f109924661f783f125da21342d2802b0b26166c1868f1905f60dbc2fd491587de0fc442685930b36245411d85fa922b0fbc1f892ed122a106448bc3171e9124561f783f125da0c5c66f490b87e20fbc2d2832300560bec976890b061a4ee2485c3f108321694191802b05f60c3478c48eb806e010c65147e9a08a08643f448d58b7e3f62460c643127922ee38787070d6922962e89326910b2424605895090ff249c442818111d5219600c802b022a0fbc1fa92f090c73ba456c84170df5203609183d721864532298c8af0a62228a3f3c87f1816223a3cfc3ef07e20fd47dd8f99092a3eca3b7c3ef07ea131a372c95b122a24fc4ab895d116a2424321872307aa05642b880cd0d860764956466f80560fbc00c83f50b9d188e73083051ce515ae6a585191a9113261f983f518590796a2588c083030fbc1f983f5110a245c0c08711124e0b7446a876f0a52247c2b588bb03ca118430f863d125e1c7c35f8539077e188c37241e587ea1dbc2b58885124e0b7446a81e5125e245c1f786790fcd079605588bb03aa249c48b80cd00560fbc1fa918d121619bc0f28ed7099115ae1f7876f03020fcc493888505ba235406384610c3e15ac497870b122e46243cf81e512311dbe0c088850e2a152448f855f125e158445d81570ab22464a2b83bf0ede408448e857323051dbe406876f20f5218634491828303245c44283ef07ea249c16e88d50302187c31e8455125e1e7c3f3c91903ca131a3cfc88500420fbc00c83f50fce22ec2aa807d114a247c039879e8fcf249c38f891707e60fd41df853b0c461b948a594528c47190c442802107de006443188610fda20f49298653082e107c03e8cfe83030fbc1f9818108c2157c2ac892f0cf224620c0c88528ae249c16e88d5122e033401583ef00320fd40558457018e0604497918d1216188c337c8bb122e249c48c866f125249fc2f5802b07de00641fa811d271d19be0aa83d50ae20fc41fa83a9021a05f43b287e70e7a4144090891d0a2213ba0c0c927110a0b7446a80c708ae02aca2b891705521b640c0890b218a070495a8679230e24620c0c8bb124e221401583e507de00641fa81811232188e0f285cf822a13220f2c4f70a26143449488a5247a24720c0c6c107aa1c7c32180cd0ae214ec0c088650eca188c3d387e7104219bc86b90ad24a6173c0f2507ba0f62292a29c6bd28a5516634485112305515e0ec88a4a8ab146468d455387e60fd436485528aab155489454538a52247aa28c3ef07ea385c7d8cfa1093e383a70bc3f107ea514420b8fb1093a385aa28cfc3093a38aaa27cfc109363e92a26c0c708c1512e44d802107de006443b807d00e6321c68c8cff093a322a68cc499092a320a643c3ef07ea321c68c84af19f544a60b09128a8930fbc1f88fab19fe511e20f8f96a887222ca218918a88b50fc454544385ca2512a20c0cd126550fe1f883f502460494a1ec8ff18162502a1dc31d1cbd50e6345833d216604c2a1bc50d2801198e3318480a86b02bc74054339c0e0c847435431863a0c7c1848daaa85f1594267542da4e60af2290c71b0a4250ae9db8486a85347a423050b5878242d28ecc5df0d2a4762a13c619071e09baa12c35d06962a02a11c60b0c1a1c6aa10c099208d44d689a82e305c225aaa0fcdb9061a3782a0ec63b0c6a16a29c2c9f705be2cda9abc2e113b54d5684085a90c220aea4ffc921021a27fa965d2cb14194ae63459196874b3a041428d8887474ae41d18a6307722c721d1c3a30749261e4c382cd14b928a6a0887c093eb28a41a589f4a59725d416f8a32a26b258450482e514193fe6097940e95cf1a249654a2da6aa4d5c74a85ad1d251a7634e8eb4875728dc1d58a2c93eb0d1c51949e186962b9a4cec99d13ea0b8c17089e093eb27d416f8b34958b2b149c28ff92269506e4f5941b1535443688684ab094e37e2a0dc2df1651506617182e51519505e1df8b16a82b)) (q (ReplayFast.packedGroup 6 0x12447d043ef83da07ac36a839a859f0b1c16743a187660ec453741e5a83605c6a0c93571329033e89a92ca805732b476584191d9100860108ce7083e3dba010c419082e33ca00cc021003201f427d890b019e144c2b9945902e2155400c802b02360794a2183ef02160e841f88073111e11ac44843f19a32322a1d0c3ef07e20fd41f98c8683cb033c2d285930b420fbc2cd83f107ea22a445588af08d6153c64386af0ede4e3a0b8c019019e144c015811b0ae651642d285930b42166c1fa81e502e222a4455810d24aa22bc2a98679116905c606794590a0a13ec49781050c8a0e844a0943f111615bc0a5807328821d7c64581710ca1191608280cf28b21b942a9870512921914447470587e20fd492a889100e624e42028c848dcb0fbc1fa93510cf201cc44c46bb852a453a33acf371e82107c66b467199b2105c671466d883210947a6464d847a17ea2a7c50507de0fc41fa8f471e76106466e45358d061aea298c57308c1141648a8505113e22c2282c91510e913262a486d687cb1c4437a43d3884a3bc2161c68b0681033e1e980cf099200ac0108019058622a4451853107b2157c08b889b24fe14dc03e8e1728910b0e1e9855f07ca008400c807d0a0a0fc41fa8c0b07a6154c16184c9005649fc3d5853507b2045c0f281070a9e254c44a86458a6e01cc645454f87de0fc42f59059092a384229ac0cf0586244429a88808a0b0f4c06782c30992008400c855f24fe01f428293ef121e244444088a30a6b01cc33a450587ca008400c83d300fa49fc2af83f107ea302c06782c3099200ac1f7811703ca14144548531116214dc82c41e58056006408b81e48a0b1eac1f783f107ea321c08383f39c26106470543d98d961cac1e285630de90f4e1e982c307e20fd41f28c0b116a256c484879f11310f4e29a84c928850e861e983d9122d06063df902c819f13241f883f507ca302c06787ab1151033e161867107e20fd40678c0b07c9033e1d080cf118e15541bc86e51131033e16183a1019e0fcc0c0872312b50fce1f983f50d7a1b0c8c0895683030e84067893f0742033c4ad83a1019e22642b882c30742033c28283d50c8605540ea80cd10d2191445a40cf899214d445485350c9a0b0c38e86c102aa0f5426481d3287e060447789330ae2033a0c0c4c9287e074c1618181126621842b887b912a206ea29ac67105850e862a983d505861324399856d0d8605643f383a10a6a1934445894503aa03343918643288a21a229ac7330742157c29b927f02de132429a43a187420f9626484fb0042006428a854e87430f5439986c30fce49fc2af81590ada1b64161802100320fc41fa84d3181601f41f287ab07421c1433688768f570b0c264888b128a23fc3cfc7230bd640721d0c021003201f41ea84fb0e0a21ec44a87ab238617ac43f868107422bea382c0cd03b201cc33a890502460d6488c90f48ceb0fbc1f883f50bd6416468084951a3519b61f783f30c7a51321f2d27f0ada0b0c26483e5115222c4432887310ea1c8c3218705019a17ac3f5883d0f3e42b432984070cea19b416e842f0e611f9e41082c3099222fc44490030a2a229c49d84d30e4617ac80e87e690431ccc16184c900420fbc1f889330a6e157c49d927f0bd641647d591411c2d193616184c907e20fd432647338586254c39184c912860fc41fa855f112249fc49c85eb0f3e10144a48c0b1206407445746bb88d62842326c67f0d0250f22a8c63d22350b0e264894724fe15444ae82c312aa1554462853b0a9214d60158019022e5142161c55112ba132493f894700420fbc1fa853511662284a2891410586225a2a8c93d0abe154c93f89591182008400c83f107ea154403e8907181622122a8c8b300420fbc00c83f1112e01f4039855119fe342c20b8d208aa3225c0ec80cd02460f5c2a989550ada13244a384fb0a6e23149f7891302b2447c39e85190eb2434464344c98c9a24f43268897116615442648955004200641f883f30e56156c35d894f00fa01cc202891f1a0919362d0859b0c9a15442c985a50e56156c35d88ab129a17ac47585510e56156c35d927f09920fcc44788c300e6344a35dc3f107ea14345cf857c8ad315a4267454f80fa1aea264c54f0991193632685510e66134c2648021003201f493f8885114d1cce2b285508c9b21fc0ed872507a604941b2867f0ade154427d83ef07ea1cac2ad84cf01fe48dc4568733073a0e7c3ac86f50d7a1b2c410864d122124be0e981d910ed14161f883f50cfe14122a8c55110fe2264172895a91f736a41868dce914313ec2b9890a90cb16942c985a10b360fc41fa867f0d0222ac60588a08aa3219449786730aa2159c28688fb127924be27d890a8aa3154489449278ea2037a47dc021003201f493f888587de0fc41fa88851186101447d891f125e01cc44a8927112d24be1f783f107ea22cc45889278bd6416428c8fb2923f0fc41fa8d0b0a32341a47dc4fb1122254c457923d12a9230e2d285930b420fbc2cd83f107ea22ac4a7888f129a252403985eb28aa4162442c5a50b2616842cd83f3110a1014455894f111e253403985eb1a2522161f783f107e63e42430c36b261114c61f983f50a611f9e1f883f511f6302c49a47ab87e20fd43f3476f883e10947c9464587e20fd40928123110914163408884819f) (ReplayFast.packedGroup 6 0x1172275c4eb2215246e67784191ee5245e1b79112912f4cb444b8dae922b098c0b390d90575244e2e0937692230e1c42f490f8e56157c2be490d8e060afa485c4bd22e922d632c88b49213462c0968488920f061c0e8490589e204bc08d4903a676125c2568e0a9203075c1ae903291ff0ac496048fd83a221fc80a483f8b8220fc9be48f991f223f40a2813f1b5923f664b814118f123e69a58ca28dc74edc37148f78c721ad2059c1872029002e44f84108007002c00180b291eb1cb428893d891e7017c11e90bc91e341b47fe48ef8b3216442fd48ed898a48e2475c23b18b123a6011826c91cf259408591fa91cb004489048df92ce0d1c4b548db89824a1a46cd00b0fe230f213ec27d172d235e15382a104c20f3246ac047022923462ec85fa919f482421f48cd86460bea238c439001611c2465c5b100820fe2456c1db1159150e28c85429193159424248c7890e1b1437a48c587b61cac365888a9123076444848c38ac24642460c683142122fe96683211bcd22f669c83211aa522e631886370c7122de1218082916b039424e83ec8d1b1a3409784ee915700940f681e911560aac717830d1d7d22ce1908dd691631b2495f48af8d121ad2456c125246d22ae0f681eb1dba0c3472144d782ae135a281c503206d22a67128fcb1c1d229e4268d93082a3662451c1c903864e7a450c5c10c7d227e034926e90d321a40d2489d90fe069244dc0a70c3609aa44cc4470349225e1878e54816b0a1406d8035016a4dca346c4ed225e1a3417d4895952e4ef41a948938e2a1c2c3594891819a04940398555124d223e2a3850d0afa06fc06c488d809e03c425f811a8c9b1764326488b8bb64e6a00cc01926a9222600c941c910f006489542cb80320b2a442c019148918ce00c86328d9b00643664169803205a2441c0192721220600c93a290ff006487b4639803218e243ec019219101b600c806c90f7006493b47d780321f5a43cc019233521de00c90ce90eb00648404873803243e2434c019221d216600c8858907f006441f486580324102417c019105d218600c8fee8f4300647f8402d803200b22d4c0190b510ca63da87b10f421e9c194483d864234a241ac6dd0c55208615882a12685161e2c3851e8fd70a141438d94823f047c1e647e783921c6a1f8c4a307e111f62cc847c8f2f1b24999475380861e5a372c7250dc90b4e3a982d28c8b1a3432245a584fa16922a9c1630aa51eae02188d48f0b143c573476fa4c24fc2399c5bb1809146e395851a8e0b1a1492646bb81361aea381c0190552009485747018a0239620d9c50103651b961b5923485a7185416946d586d62bea328c35f155119162cc89a88b4b16e441a45a3873e4caa2d0c351161d13e601284f9059a0b4449144f9910600921f7c1eb07de468c012887905a2237a26bc53922990fbe14f845926610f5e9d283c882d7334428a40e78a1648f2012c16b03d207ac8ce82b70e2a454c01280e70ac2007c93987111dee072c065870b0c82169c0148017231213dc1f784870b4a01f428a84d707ae13e422c85a10b2a07a42ce85fb0d5e09022d0c1eb198513e60e081c70052005c93544d78382071c0148017018e49aa1ebc65111b5039e8ce871522a607ac0f482b70382071c065870b0052005c2b08447231206941f7811a804b05ac8ce871522a607ac0f482b70382071c06587110e16169c01480250b461684073843f0a9214b42be908d088a111c28892a90121039e0b5919d03d207ac15b80cb03821c548a985a10396071c388870b0b4e00a400f84f90afa14bc27b84870b4a039c443889310fa2d0c44640e782d6467438581eb03d20adc0e084f9003e1c440e392730afa13dc29780cb0e2a454c2d081ed07361904322856f0daa075407388f91262243449b83d70d0604ac0aa85370d86135c43440e78b4e00a424380e7120223f429b93888dab22f407388b88ca3235c07388d08c8b05ac8ce81e903d60adc06581c10e2a454c2d084f90e22071c00f81cb0b4e00a429784870b4a252c172891a89f305ac8ce81e903d60adc06581c10e2a454c2d086410ae613e22d2c71514a113e622b85a7005216740f584550a922f0c95484870266234446c88d711b613e407345a18e1646141f7c641003e16540f4801709ee144c286880500fa32d412288cd1196039c464416b82d6233c47482db11e50ee68bd8e8684ef350c13b8e44870309cc1428d5e82d705ac1c0915f116d0e062d088e90762075c47987270b4a0f8c3d887a702d61914473815507de0e0435e83b88c8b07b40f583c3211d0fbe47483b103ae23cc39385a507c61ee43b6816b03da07a485382eb0a66239439583b90e1e0d0c09081bf0afa227427b82f2877323a41d881d711e61c9c2d283e30f721db4853853302d61cac8f5417d8d921bd20b5c8f707de22dc32287b90f621db43d383b911e205ac47383cd231e0c3c0be43b991d2055c29c8929113905f647483b903ae05540be80ab26611696474835d11390fbe47b83ef23261692322c8e922da2272194c7010651169633988f48b43041444e459b8ab2144c26543ef8cf223b20b5c16b07dd164e0af83cb0355155620287028aa70bbc1cd454f8bb208f484d45058a1e4bea27dd141205e017402d878488d712bc24e8f5a87eb1c5438586b087e71a1c2f243f1894e))) (q (q (ReplayFast.packedGroup 6 0x9c405782890506170431f84511a8a0e94395849d1a9a108c20a8c632526351a24ec5c10c22115431f83e515ea1b2c9429018850702bc1448085217e35444a08085015e0a246a890bf08a235142108417286a351c222806122b635248a084dd1a4e352c24e84551196353c1dd83bd0a8502be04290bf04ee18441f78271015e38c414185c10c7e114422a82d50e5639e47418217095e39ec2eb8947905e1bd2257c0851a860b041548c5d0f161f143994283810a42fc14180851d0a42fc2288e79082e39ec030840f010a42fc2228e7d1d0a350c2d88421286a450426e8daf1cfe039424e8b9b0f7e236422a8e82815f021413b90bf05820fbc13880af074b17043088946815f021485f8e85015e39ec20b83a4815f021474290bf00d6178c85884d3015e0a0e42383a4815f021485f83a5010a1084a1a914123b636bc73f9363175640b2042c955050e0a0c13980af1dce0a146c682c104e2255c767821912b23b3c2578cf50832108c7bc8f890bae104436d8f2700222384042857b22d512be1ef82a925263de462e878b0f8a115c27d88231f1a12bc7034957810233d44ab895988a63dc24abc419277a3de2040c045010125561608955050602bc1438f8f050a36342298f71082e10947bc8cf50cab4dac32a4955850e0a0c0578f8f050a36342298f71082e10947bc8cf500d62e824a9c13703a125462d089cc929f3ddc2128ce8929b0c846f449478c7e20fe1ef82b10bb220fa46ec0d3174120fe2fb83818c722192057c459050a0a0c41f838105aa02bc4a848c581220af2057c5c105060a146ab821905820aa40578d7304824a4c6c38c5d0f161f14411831509160c0469791071ad102be1428283047e31ac20c84231b0e251c0574381850a0a0c4a88283050a362c41f83810c2209c44a68245082e23746c39225206a3934462863e907f0e04308828505060b041ef83ef04e20ac44a78d8b0b8220fc2ec863f0bee40e480b8639232d253e1428283129e25462288d84929f0b044a6820103fa0a14141842518d642e491f8d2f062a35ca4a6c285050610940418c6a9297133c55e494989a22af21c0c28308b20e024a3c5d716bd251620f8e7a84eb09d41458e5092871394207427784ee09d41448d3c9283318c21284511a8924d67c78cf508a610947b848dd884a40bc63548cd865a477a423cc99084a3a12422c79b10f50e962288e78815f02bc1d2483581de00b240ec81d021604344af481d92de04144c2481b838e072c07e47df8e5214be41786f087db012403e91a925261f7c02e850509f20fb41a285c30882144c396852e8ff3167c17c47df8b860fb41a288dd009215fc7f24787a2de353a30ec2610c39195615e805b1741162e07981368aff11b402e807c89ab271427f8afe88db0b0c1a085d50bed0e36150838d054d0fb693a83ec8893085c04143ed8882113c1f680ff064239b4739845308a245e46a0891f1cee00e40478605238d0fb62bf8083047a08fc10b91a9252611041f6848b08a6113c2289179089238bc7358dad1ce639dc0f185d1097e11c4737444988da34b42248df688db16f424584c3097e162c7ae8f631b063d947a786590a32135401d846d23c63f622c5c1e1089235546bb8d7b0b1635fa224c6050076083c5b2877b0f021dfc7fb874d20a6305428f82d11e96317476343ed8916112432a8f451cda3b0c6f6845308a216f402c85d1098612fc6bc91791eae3d4c7a8803b041e135432c88090ef61e043bf87f10e9a414c1f6465588823d52224c4c5089237b22bfc3170afd16061388bc3126a42122bfd1a90b0213142bf86550e8311047534655a52615fc32a84411d2d19568d48581097e15fc32a84411d4519568d48581098615fc32a84411d4919568d4848b010615fc229823d042e1a7c26a84510882196471a8d491d560a348da88451096211c7fb87f10e9a414c62e83ed87da250441a457f88a615fa2c5c5d108e115fe8d48581097e1314041823d09164a4c2bf8d4f1a76352c6a381e30ba211c42288d528aff16048d484bf098a130c041823d042e122c94984510b1615fc74d8ea11d321a7c3028659236a4034003457f87d615fc7588e370c0a0a342da86dd03c6174428f8731105a195432d8ff71cba229407788cc8aff19642bf8eb71c7218142da92c88aff196428c808f0d3e13542bf846d060a1fe43f987f10e821f7c42291d7087219ec7288e3f1cca1b844528e870646250a2c5c3eb1d663a747568e3b1d76135432c81e30ba2181414685b5103620742c5892f0e8e1e1c39d8c5d12820fb24a1c38722611606041823d042e46a49498453089e114422083171b7636cc6d38db51a4e36fc1f480590ba20a342c0494185a2000a2c0c60503c6122c36e851f08e216d4398882d1b6e195432d8ff71b5607e407d88cc8aff14642bf8581000e4014236493f8076470449d493d8ab2132a49dc03b182904ce34481328a5f23dc2cf85590afa06f439c801d117614bc24488e50b35061630281849273144c8ca49379ce208647624935a332481a499d0e505f5149e29387e78c2e10fa292c5250fcd24c6366852e925f18141f585b50cb2410c7fe481f90be420c60944718b6a18141f585190cb2207c2c587df0e7611c2493c71b0de20f6c1e649238642507a48fcd411ce605dc6d6416782ce058c016445d8062) (ReplayFast.packedGroup 6 0x1c416042d7850a0b5a645d0991dd91ba66b2828719251606374858084cf099c0e08ef90b2e3bb2131c08104e22f0c9228262990f09dc38d4c738e1e0e2c19f4b9b87be0ae415d8063173531be031821298b3006c2a14c3d91924932616ce53061e36b25c7cb8f23ce109499c4c0d80e6266a602cd1f1f5210947e34bab809e3fea5cfc2af068501c613880710c492e6e84c8212971f363c6c9841f18d91a360d6868c96bf12cc4814b0f93b625bc1a889ca95f7183436785a88a8700442a14ae7a1d21a442d44a118df63ba42108923a83e248c8a4495d92ba3a2420d8e9292bb108420a8e9e9297109420f8f93092e3e5a42dc57b0ae614344ae44e78a2a15ec27381d090874edc267483d85ea0e6c376c6d30b511a4e84284608d1f0f7c445885a84eb09d464781411a3d03d607a908c8b031bb438d44b58aca11821dac4b109663cfa17fc4ad1be50b2625984b11f490a361468e11191a106470c428d851a109420b8c84851b320c20f8e0884ef1a4c34785a884c748a41da407184c61604038824322f207f414141a18b3e0bfa038c2630b022f0c14681a104e208e41b7809300e236842838abd07ea0b248c34071810209c4817914f055200941ef86a70d5a255c038864726d621d413683870cd212d49058863033e0204138879907be09dc431819310d512d61e8924f10da12d420088628b0306842c0824303fe2e8230bc6170e35160613880810342011497483df047248c489e42d990d62e82146c263051a0b64121917903fa4aea16cc263051a2f0c8bb8271158a02440d083df010208e43cc82bd03820344069914f05b23684285809285b317ac1a2806f012601f402380490fd6105c2bc85730e360694230931d0b02210c26f89f105b22cba146c1a104e202449408045196e220a0d0c26307be02041388245049607f40d0917720362f0c410883d1296109c6d086ad12ae0e3c8a793bb0026008c8e988e1117e0c841468d3e907b0b6c12241a1848a07fc0fe82010496098c1ef8081156e20f40d08afb05621aec4ac9190907b0aa401283df010209c41e883c915ce2bec508883c95cf0f241e886cb15cd1fae3f592de960f13843344afba77a330a573c72926b1252e8bb901b084a1fac9678c0c91c34a2c693828d1b7d20f613285c70701098e131883d048607fc82f88e1107a090c0ff81fd1296098a554cba10eed252e98c86b704e201f414180471552456c26e850f12952aa652882851b0129467348e75082e39aa470c83d04860b6e0fe81f104e22b1404992bb05b5229e75a8e8f082e3a6a41ec451107921de1c38668907b098c11c808104e221dc1b788a70dce1bac377827700b6018447082b7078a0e1c472886284ef0204138807d174200540238a5126d6218c0d682f704ee0e1c41e4a5187be0af44ab89df838215f2453d02f010209c43cc82a9004a0f7ca0183d10382034c03e8ba1002a1584434487784c608e41388091057202044e68387071e0af406983df00fa011c43b86eb0e360dcc8ec886290ef098c11c827101220af40698ba101a2070456280810f320aa401283d10cee21dc55e4263848a07fc1258ab708a20f7c0408a110126116445389df010209c41e5826307a1277e9de89de84c7057c50882a9004a0f7c0408271071e098c4ab845514a2141c55e887703261342528c847050a29166518eb5084a3a3a453c6e70dd6229a508c2b124e6277e3bc827307a5229e4ab871b0d1242c43bc884d050a229c213841b18dd0b767748c49084a1bea16dc50b05b60b74128917f0246277c3d1876122a11dde1418776939b2bd415c49c98c2216a24d4c023026d0b764e482dd160d25469dd80fc907b09cc142883c85b702041ce82d905b625424aec1d10a2a1cd409b80f5099d254e8b381930312254a4adc6e70dd61c6a4acc37312af1a9c356871a92ab199436b494f98024064306828a92973d6455e494198d235d420c8d7689d701a42754925924a3dbc20d8f68924b10542108f7691bb1e8493e48c5a00e4acc68184171a1d0f4e65d88c507a632f2462c41708323302427c6390d650086010894f1ed1211e6cf884f1b2119566fb8ce5027e3d8a24ec5e5105d0a2e1c0863e850727d404982db05ba03261a589c88127032416d809284eb051409e8e28819325ac16e8a32815f1ca437940859eca12c46fb408184e20b041ef8085015e127413a809b08a60204064828b1cf219541418c9922ae4a4c46e89251cf50a0e13882c1010a02bc24e808101920a2c2298e790caa108c20c82831cf6175c2068f270a22231232ace85108e105c46e89411cf50326160808104e202bc24e827508a6026c04283df1d2a19540648ca922ae4a4c46e8ea1124b249420a8ba102be4bdc14140c984e20b0404280af093a09d404d84530102195474a842308320a0c75085d721163c9c36d801111c215ec8b580c88cab303432a929e92830184a164081815e114c04289411cf2252c0408c9908324ef473d494b810a02bc22989411cf24c644234941893a02bc229808505163a544a08081195210649de8ea09283021424e80af08a64c6460648cb842621fc43081d08a87007444144af8a1e42c224ec459015d0ee60e381c1034d0a2638787070d650a0e0428eb705163a0213ac08504ea0ee213bcc73129502be04290bf04ee184416083df07de)) (q (ReplayFast.packedGroup 6 0x36d41878e5a86b70d841ad8a1286930d841ad83491449280e53c836514052a5639486b28c2f18f415082a7078647a2156c2ad24d23592309c6130c2d29d6082814c8c8f29d450140918c8e02441ae8365152937be12c83cc9bcf21944ad83ee9b9f31c417e4da986b60d845184da787ba1a2ca114691a0b61a426b4cd691e8210547a64d698836108479b4d31808634c259ac5ef1ad22cd26d1cd6915253686394884e9b3f1ca437a4c8787ba321a1b4c1d1055e0b0a1b3d2a506d20d9a6cdc5970b1e17ea6cccfa70966389a32ac03d0ca934c601d803f1a61365e38787070d6136562ac84d09b2317142004d8f8e5222d26c6c5910c7d361e7e28fa5082e3ed26c1d40721a535ee43a82bc9af345643eb4d698bda17ac54a4d6589623eaa281c7250a05358613b887c9abf005484e477789161dda6aacea91e3e0c2c70e479590161e548eb450386d6140a00cc4f9003108b60e98d5484230ebc1084081810208b2164c4ab0591099e157826691bb449446e427d8b7209f2443d19d110d0b2e2c782ca922b01c4830487989f221e242cc4f910b10e2e332838a8f0b034448a475380e21d4a097c12f0f091e1e0f88786901b074c40641f783c607da6abc1db246d3556092906896cb0a445b245578aae41aa6a5c3ad228d02e603880b89a4f349c25594129a4f3e942588e0c8927349c6f584931e75349e24784a91bdd34660aa914c934b0cfc4d2886099570a841378c7185420e1c1534c31965a0efc533487d934a21f25e1c36516552d7e1af835d14792d6e20e8f3695cf3cfc7a5841919c12b8679e8cdf155310647a44a71878609ba51acbad146a2d62535cc1521de3ff2424c1db0766212252cc2f7233e0be2424c721109128d62118b5a941f4f0c49145a38b46505a4a1c7a109e1028e051826e926f2d7c7d8491d94ca29c2485cae121bd2386573871a845b08b49418ac6907f4b5c17b4221904e325c1108e2e904f0864113822519550e2e1c582f88fd70e2c92e4799923a24da37bccdf044e39c211bc7110ded08b61d983b114b108ae3cc822d1d0a08ac679422d845a08dc64c47999e6a399c1178cd487af0f5c1e84787800a42620b4c1690a5502a60e280a910c11dde1aa90aa8ddf0bec94646e9a106121a348d3b5278216a232ac0411a4d191e1b0835b06c628d22a1c6910bc90b6e845840d0022143c7fa42d78c321c6a16acc69192e0a4467242c1913e250c0e842858512432c9ce4273a6b63342048ca0906be283a040c3af07760ef4535407185aa01c413982c1047a08fc0409113056e034c554408184e2020416083df04e601c40488285205e17cc11e8799047e170427c8611243631c4912914f0b520a2c31c8387056619a4131c5130a22098a142c3df050d09ce13980710122020413882c107be0a1c142823b0d5e0ae415b8e150382243a142c2c104e6444c3bb8459012109ce03880910b8213e40408271176e184490d82870c721bbc2f988650f6e20fc159824106de1abc1399191079211441c3827511ca50b4976828518ce1954141c423083a499213ac9231dd2108c6244273904e352c0a04263888a15ec515933e828b048c8e8917e8137072c31782bc8127028c96e409184e21894038809105820204138809b047e08ec357836f012605145e1901b1b42108c09f850711861fac4708abd07920f44262838f207d051604082712462209c0a08d4b0dd2392c09f826282833124491842308a63ba204dc141013645e403880910be6024c288840d028a08f480d82d7027a4724470414584e202440a080710136144c55e85110d462f0c2fa82c109f2020412082db07da40bc388887505661fac86684b3095a0e1c47087870cd215244854141813636848bc8071012217d416084f9012605140a0901b11c21cb4817804711ee01f4323854281370b04138808100e202441ef8d19048207f4049827501360a0c139427584e20204038809105820f7c68c85f509f209d492292810e16191c47b42db87be0af415c901701a2453a132c4b119fd0246040827105b62f0c160809100e230c411d82bd01a2034c84581cb047e13e49f6826d04ca0b5a618c2db178609c404882c100e202048bc92bb03fa090415e902f03964fb4618833a85b702041608271012201c416d823b05720af40e593ed24a2355427c82658b8609941b94d55858209c4048807105b608ec15c808127da49441c382bd01a6422c1ef8d192502491469e42db84e2020416083df1a320b6c1204d4b870e0be42cf925084cb09941c38a2384ee0d0a50ec15f0795278650e836513c1287650e8a229a9334e41204d13814609b2376c5c11a251a8639186a08d9f0e6c36786ec85af0b5c80d4d3d95b23ba420c8c489a7317647764c718c22486c31c86eb0d6923e62568dea8cab31c49858d96850f170460093810dd61b9c9cc409b8d76026c779901684eb23e414382750ca934a638a870b0d69348636786d31109347e38b81cd09e50b5e3f5841905ae1fac20c9347050e366a68dcf4319ca10647a74d19808a4ba4817913c916b18e435847878f0e0a1c1428da290e340b443888b49a27508c31f4a1d869a2872139cd131dca09cc73b4d13850e3922660c6370c6209da4d4c01b13511b5e29586d6997b40f48584cbba76e42324ffc92113fe28ea659cd612051324e7e7820c80e3) (q (ReplayFast.packedGroup 6 0x34443998cf8805706542e0802b0bfa4d3c468872d0d5e11542be81c1057a0b3a015c1950b8213e411d863d01461cb435786a506de17cc01586d508aa221422c88c30afa21140de81c31b2643949db9203112e131c91746d58c22508c14e81c3146a02ac2be8fcb145d00ae10b82710552115422c88c3053a09642d18f0b0daa4bb40158bd30b7a3f643bd87811fee1f1462e88231ed11b56811908b14b2239444b40a38c7a065411d85c10bce4fb42fb92a708aa16642eb85d508b2028c14e902106e640dc27b89c512ca297c4c4850d15fe19cc33f93010daa278a81bd12f206d40ee2638fef091140de26a89891235408604d825923c2486442f8903099e299a0cac19520420b3a80dd30121294036267850d103d0656810863d201a06541bb88c30a2240cc7bb500d84b240320cac5a3203600840ca9033a726034c2075021848a4ef47bbcf770041407642c82f51f8d406e1d18a40872b0e541bb500d88b20a72162cf93277a1634162500788f60dca051c561018e077c14e910310f2028a802c989221933261868cc89ff70f347c883729fe314348964e9583223a527c8cafb1f220bc41cd4fefa5c6134268bc49b1a2d3f2e0ce865c904b32d41968824907f47cc9dd82b5107d3f1e38182b69f8b0ac43eb4fc390be133a7dfc51311693ee651d896f05ca28c259ccb5316720b944fc4fb583be158489d4a5fa3f619dc4e2498994be26227d9c48b0232443245ac72d11693ec60ef80a38352421c0514fab85ca29b2484c599182624227d4c8e10a293e9e122836f23bd272e58289cb05ca2c320c5c18b10b93e96060802c9f470cb48f94fa1a16240a48ef4f9f9d3a107c75c4f9d873e292a7cbd09322ea1664498491d89ba0d52199cfcf0666411a1d1c3a3123a267c17192ee9f274ef442c9383056d2d162568df8964f07040d149e993d22c9c1728b449f2307141c483428e7f0ae442c82b70e2a1c4438180ef0e7d3e361fa8f798e060aea787cbe502362184077834294cb108c20e8f0e89ff142c27f8970945f0f6c2d143ab87560e7c1d98a2e8b47458c53285a29edb199c26348fd9eda1c6a1f2c70b07c9082e1f781ab1fbe3f74089918b041623f27bbc31d0ef13dce41f933f0cd106562888376831706540c581d097cb004c5f24f6d8f0e192a78bc5cd10113c2e78b8f0a9e1339e41868f088ccb44c47f3866522d1299e7ab867316562d1c17289ec930b29b453382e513093d9643083429ebb1b243314f57965a3d465a482e513dd3d1e7a384ad27653d3e288840e9e9b12b47a643f19dca0fc27a6c4971f453d2e2568f6e9e8f4ec47484f459f56126c7e14f41895a125c67d4ee5894612b47724f17894612b47b54f13a152231a1f8c3f1289d3c2e7c284a71ed932560b0852a86130c2464a4ef3863e36f2778c4cd035a225a776ceed061250ea776cf0b061a3a02773c70f0e2a1c5c4704ee5892e3e7a76ec88b0b513b3e7418daf02ee350a6f7d0a51c46126c70848e98c320e4447493f8907b20f400d801d1bdd3b2e06d9026945328a483f4ec786320c146ec4ec3803a46ba6c9d0e719b2364a36fc6df158d3afe67380db1b093ade41786f29cbb4bf43154d93a1ce3972539c01514e531d6077925c98db156428a4a3d947a0d7c5184847908e364c63a842118d9364e21184271b25188620782790c413a9681d8d7c8ceb299c5938539165919c64c289e90a7227ba336c6750cda19c2290c4df0a413a8e5ad8ae09d43007406a8428908701cc504450f8a1e210c8964c89896632224c4c989265e260a17fc3b505fe37aa16bd1b705ae4942054c1cb01513a6e0e0888103493a5e36583c89aaf04846ab4dd786120c7c6eb4ad395a6285274ac111030e227c0164e8992320d22732c32118fd3966837820e9caf0c1472b4d65862e0c1464a4cf79dfe0c347344cd984c216a25adccd916b6335a48dc91b1ed532462e191aa86930d245024c31803a39622f6c5ed15b92b5636f8ad489d313a407a4341a77a0d02501cd651861209e2138cf68def4eac11042318dee280c11886f6844308844138c9086830d4c206927d0bbe0d02730cca3083e3a6a72ed0e10b51396e2ec93fc9cb3006c0b68fce9ca309dc19e4e478b862342098c131211137be0b6889e940b37bc50244eda0521e3c27684ef0bc2391a66cc423082a3362725c45119c9280e1128ca286c7280c1b083631435392667086dd19c939062e19376873303dc1cc4d65862e0c4c740494d929a399a618ce71063a3cc2323c42905f90d6e1ad864691f70bec0d68ff887430e8461848a986163c22284c8fb06423902252c68b1ac912367e58509094a1232284cfcb0a1222a2722ce0d1c3e12547124e39894e349a6b2c8751ac936362cf8d8c907b20f42094d379a6e0c2c6b7449da49e1272714d2c51d1d35ae1868d6a9c4f0c3478b4d719ae2354a70bc355120538561868f129acb35944324e13863a0c2472b4897a862225a41ed0771115063e0cc818f03a1058e0b1883c8a5b1b342964197832e4132707c2fd0f36497249bc30d1e0d240e49b84b11205257608588ac914f25744534e0b8e5a44426d1c37706e21cb434586b0940b28141a38a089ad31c5c38686b2966b2cd46d14a179ad24172201ca170806286a50bc4ff0a16285a6f7c3612849359610483f294f30a846f782a6944b) (ReplayFast.packedGroup 6 0x33320d0c38703423b4a77cc5af1df13af62d785b51d7932a6669830d1951332e6658465083a3bfa666cccd1dfa3ad2666cc9d061a333420f8f189e130c3479546d19d560c347904529a332421413686d10a513bfe74f830d1e35332e20d8427193a0c346654efd861a3c92759ceb9061a3ca2730cf23061a3aca3fccc710ff232aa6a8c2931aa1327673084270836327277cc69b0cf53bc66468321194d34263718d09091111de011847712851a36897868c9dcf02e48dc87b6933f3bb47f3899e9c27384c7844edd8c622382499c0b90f6e0f7c38d46e98dd224ca768d4231db93b260c481148d1f1a3c15e49fda4b627f2763c4991e7535b61868efe999f32941868cce994733341868ca29a9b35b41868d4c9d23012c08d4e8d845208d463c422f990238141178dae921b3d347a2481b857e206c4864e39929a48647e840b3839202ca12ac22304a936168b2894c9af713dc71c448d89ee12326b4c72b26452ae627c8d7a8fd71c1c3f541638052058a448c50111210ef61de8ab884cf071c13342cb89f20b2a41ac6151b09149e052852683db07b441a49c983d6272242dc51310b5232e0f488ca85b7175c16d42859ad20a12238c49708e102ce0de80b28c670fbc31947eb8e221faa745c3171e592b1e0358240887b420c364843d24491b5636a8591212526d656389b515bd38ce4a6922d1fa136764a68fe71fa102a613b80a882f727840bd81791a59127e69a849f1b3921fe15e89cd038e42421ddc87f03510e9e1dd8211074e29826b9cbe502ba4b621dec3af074e0ef458b4b1182260444016439985f60e6417c49e19bd23ccc0bb8d72939f278458882d1139d02a6054833e9b2702e44e687b69b0f02e415c87b682fb1cac2a5817c9b0b0acc77c4d4790ea0aea67cd159040e1c5443e4c8b85a2274a4a6c94d062e0c4c18c8dae929b253418e831f1b592d163848ee6964b3ebc8508220963f3d0483c4b199d8e3bf21b2c9c506ca259257dc42905ed267e4cf831d063e36e2533c81f0995272e70183211d05267e70083211d01249662493bf124522d6100824490930b9498147d5871645cc64547a58d3206923b5c72b105e4c8a3afc99f270a2a8a36bce25093e3f0236ad17502c23e5a17ac2f507991926228802a853307fc7e2414d83fe1f5a015c02b24ea00ac0a68082836724943b58f6a82d705ac1b9414d8c9200ac36b8cb7029a0a641b7875f078206ca0a6c02b196e19240a680470236464c8a0805b00ba011c817837307ba1b540ef886b22d602cc901475f88aa4de236ad1410d7f064c89b4649829a00ac36b863d22460a641b78cb70c920f341ed86bf07ea218c39689328c9300ac22c902f196e448c36b863d2422192435fc6ad10c60bec3cd89328c93401477891fa8533053436a41b385ee218a0a6c02b0472053414b82b90e16115415b81c10afa0a6c0e3805b2282069431d84450c9213e449888890e221c5431e806f0c3e0d141e68cf91ff60e6c2898511103e240c7ab89cb13d219c435f8fb910922ca458f81b3164905360158239029a011414c8cb71f8d19d6023851302350536015829d04b208e427c82cb0dae18f422a863b088a053465b88b50a264a1c0d5836f224632dc17b8896875712c45a2414d853a096412d823909f20aa46c9821700de09c41a2867502de3f7c0d58fdd01fe011c15e88790e2a1c2c3888afb2176122c0888373005a4b4c029885f231213dc0a683ab1ed23dbc6c28e791da23b221d5c7e91cf6105c742414d9b260eac0a6875f0faa1e94533842b063a3a3474586e10a322ce42f58b5094cf1fa458c84170dc235442a29365251d1e9618e93871d2119d614e8259047213e4165867510ea08e42d1912306e61e946a38a67099e199c44b4d47891614547854675847213e41ef82bd18b2071c0e585a30cea45044928cb706e609dc969885f24ba40ac267857913d23dec6c385191f0119d61ef848b1e1615e465b83730a2a497423d467193d23d5c33886750a723eaa58cce9f1c66351c9338b19251d3b4601d85cb101132de00a8cb69b2716f42dd85af1d2534467ca8c5d1da133e614b8f9107992bee0239287235a03bc3344a35864237e2374c3db05ed1b5e22284550c6a00ac03086e900fa011c04182390c7a456c27184dd099e240c2bc8e4d23f61664162942d27d609640e386d6945f096c7e346e98dd218ec31a884589f222d2374c02b00c201f400a804708aa1114726915b0b3213441b9827320521ba417e483b848a0dda0a9d3b91e22106478c40a3858a477a015c0a310761a9435586af00560a5c0a985c109f20b3c2f9863d08aa230c2be8845079a070c57d871a9077028c01582970daa054e2e0898902a60adc35786ab038220ea4c4c23b11a1054e2e092a7274e0ae2051c0a302a60b3a0cac5130231054e0518153032a00ac14b83d305362e3c31e82170c7618d43bc84f90b7a47bc9808fbf0cf247ea0cac0a302a63e9c16740a380560a5c154863b08aa11147c981950145202e190828c814709c414d829701460dc20cac2970c763e4c1e9829b171e0aa4138819482a7054c36ac63d25d5054e138802b05360a5c31d8455088a3e4c36a82a906ea028e1e98779171e028c65a8227065a054a36ac2a91f262e3c1e98195842e028e3bc803b0b7a3f648f7877b0f02036c80487c51016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6941ad83c5078e082c27b872b0db205bc2888285089a020c68d866d15ce4b846cd82a3854649442a288130f8620c4411827d1dbd11362b190030aae0d6c105872b035217d42f986a3249e22ac4324285a0460a120aec18d02ba082c3958563092611821adc3c70416158c226856900e20d6a2b4c4f90e561bc40d486c70d8a22122abc1290ac6228a244d3e312a11136038890a8417158c09484511146082c37383c5078e111477790030af61cac22685c1133e0a1c94290190bf6144c28886a30c164db422c84f9034a49ec2d481c714aa3dca226c56302521144451820b0dce0f141e390030e5602e44ad844d10be137c9ce8862889b082c1e384510252158c2b483d992062af21dac09303490a8e1da823791f2238a105c1290ac611640d5412982521114094820b0e56481c3c69335078a4212105c1290ac6082c11b84471fba0a8c371420b84163fb4094872b0ac60f1c05c87b70de20aec05087e68417082c395856307b2427c36286f087b31cac2ab43bba6ca0fe2105c12920061cac2b191930222130c1058bf507760f1c0c4908507b2493c378871324ba124c00d80a110b6113427c86f10b8e14bc82587b6889b3b9c2fe43d9888a04a21ddc563088a1be2105c44d03361be2094c129078e158c37c863d025106a614486f082b70d046054129a00615ec2b18489077606a40ad81290e56400c2b184b91e2504a62b190031dde12241dd86f907b215ec0d4863702b60724038812909f21cac4a489ab23261dac1f28c7504160dcc6c249aba50e2b3c4d58a1500e6327c6528519194125262b183bb0df211440948f468777158c39581290b8a0624777848907b2400c2bd83bb0e221b9c3628c7508c23b7484f91c9009e3fd48ee858d196e002c55e8949092e3e7c66749499d323abc20f8ca08777158c39585c5031213e41ec90030de2114431886370f6e02e431289331b26321c1dd81ff1102216a2e2c3df0f6d12262b184888253158c09484898336116437c41298e5612242b190030af613e44a49139077601c409443bb8e1e1c5437886310c6e22e47d441298912008c00e90030af605bc3958cb70ac613e400a83bb1292403c06a82a901d603c407791390db22b4c16284f50a2a02e43128abd1266256c10b86c70d8a11844428ff50b56171466581290b4a35c2665c03b239e34322e2c6d90b8a1b442d284971de916962d2827c95a7453c41a871a89131cac24489498e2e3f02244c949017212224cfc6af050d25268ee9002891313e41ec8eef200615ec395856308c218c431b894903521b9c4ad86eb0912321c45c82870a2a0dcc7f2848b158201c44cf4ac1842e020c7d7499f8fd23d1479c8f3b0a3221a24a4c1c71a261b8e15d87b68b8b158c37183c51d4e1714622872b061a3c7405c8c7490d32b044d782e515b51b8e2b18f7d0ac60c7475345c58ac63a9c2b183c71efa1be4228802b06223d52201c7b70b8a1b8c20185c10b2221a447291410c4a498c1b98fe7199640cc344924d07a202045a0899e90d3100c2e2863707a2020422a8fb312911b8e3db86250b82100c2c8863707a236747e8894d03fa03bc46a82468b2b122c2ca469f8d3e50322cad08d07e113ce1e88f248807100c2c885950b82116422a84f31186077c8c48da306e61c243868cb7205e08e443481c5038e1b8a279c4030b821894461837324c61eda201c5c11fd2115403885c10d6e17142ca859103be462422c87090e0e1c342228ef7206a32dc8178869038a13cc201903b211a009c1f88ad29b4b011c6d24fff808e020c92482429ff716442c692429fd3092c3124fdf835a46648a14fcb8df2453c81f46e3a2d61b8a7e2c157203d098e1318c009f831c4c4994fb98f7e0fe252bc1250a024542529c341204925f652b8a5305ca25f27d5c4b923593e5e25c81189f2b005c014811a9d133a2404845f99a5217e232acd310ca93e4e14b921a9f0302e414542f585ea0f427abc2a12816097c1e64f4d9e7a1fa47384f459ce61fa479f488f895a1fa23c8c5d10f2108de3858236870317041c08c00829f151c239888f0afa1c3c0a74d0d80763f62244d3b711c21222595c4dd0a852c7e2118b1e93b72cac5828b2913b61e7c5184b1f882a34324a5c72b0abe18dc4a3490d963e252c4864e9f8af63f3c42d4ca7993a3a7c6534edd8982130c2304a35946a39e2375c6eb0dce3b727a0c50d26193a7e20e8e9e85eb0a5417a4f3394564e044984ab5920615cc85543a788ae1be2108c211074e2ad2371c6470685138627086e281eb138407a4791855601643c84a7d8c0a29f224ec6f1090a1272795c5651e53124c25a41f98b9a07e2792c0811481124e45887e70de10db6249836c9e4716e49a4820e9e431b2c379c72b0de53c6e31c91949d27222c2094cfb884610846534491892233ea141d2ed05063a4a057c6cb015d3c46207840d00224e326a4cd4904951b7e3368021118a0f8403886de9e1716ec7f44eff83d201ac0164ed39e7e11ac6f94e978de23a5c37c4d9f87de20bc6cf4b45968a13d2184c31d061122a64548e789d274ee418692ec971f42c481182448bdb3ffc82b85ec919323248cb43d38ef20f4c13d8b8e999b19b418b8778956b2ad41d48a52919f326c2138e928a4700ac15042bfa1624af415f40a581f2029429188ce823f466408f4ccb9996) (ReplayFast.packedGroup 6 0xc345b643e797f60f9c2038bdb061a301a203c3db17ad0f9e5ac876f00e22fec12783e7000a078c1ed83df1e162f7c0cf83c9079a0a8436c91e918262ef45f08bcf0cb618149448c03011e1cc441984070e9a2f2c22e929316a9304e0388bed8fd2122c91c4bdf8e260f6c38c870d0e2e0f7c49386f117b605bc1e58ccb054247a46224bb197be2ec45fd8bec97632f7c1908bb08393093c32e41a387b6070c0e481a30b452fd61908bb2826317640984bc3978617d42f985651b3d2f0e2b287290dea144c6cb44959c0637fc24a87e8976f05dc6914293852618140478eeb21de47925cbc64f01b629aa5afcab927d607042644a59896229625a2cb5909522eb2592c44f1c052b4e1b7838b12ad1476242924c839f1b0c28e41858b72061204fc1cf013d02ce12780b2959f16dc7fe4abb8a6e3f1223bc01508ed1a6e383869a89d306fc27442db8b860b6a27dc24f09f5273639588b08bb71c542ed499f86de020a0a7c50d029d19561fb86548fd71c4c3f5420d842616640f4858d1a8e0832483c191049e241a487c5911f210cce1ee8332894b0f7425248e9842e2c92470c04b1d2921de7ca8f0e8a43148465d46919f4e092a310d08b0c410da61ef836886b3347c348414586b2051241fc4a71a2d1df68fa883e8d371c4447444e9839613a2246c48d1c89177e2af937e8a870dbc95c44e78a2619ba270c341225d10f60ed83b106ba2aec839426984d209b404d8b2084d7013c25f90b68127024c05c855f088a10f4487857b08a21434131872b0c6e150c9de84e1133d024e05c872b0c6e243c5db861103d6024c13590d50d96321c2bd869a812718dc4878bb703d615ec2ef82af01261b2c417922504121a6a049c4510abe1cac31b890f176e18440f586f50e36321c4e680931d3e139a2efc2630e5618dc30881eb15ea1b2c64389cd10ed150e3958637176e18440f588e10bbe150c36584e50af61df23c3cf41182513865db861103d64a5c9db85a90f0e1b2c3be8fe309c107560e981d503ae25aa4e6c90f176e1844131863703d6368405c895690ef0dcc7f4449f893e125c2588d32906b38f41d2c497096236da131cbb7121e07ac2af80970c220e9438a8711106a0f9443d85d301260f241318876874b2edc3958b4503d60e943088381250a1b2c4e6490f976e18440f5890f03822b3c31b872b15a62d141d2912727324a147c04b45976e18440f590d526da1b2c942838095a72b3c31b87b70c2207ac6c783951fd1243e4878acf8806486a54ac4e32065278631e845507920f92325d213049505ee0bd89e11afe05d46f9416983d646648f481688bbf18dc41788e089e3182c32544ef89e213bc2ef841094e32f1c0f64a69854e29c41504a5989561b5a52ac2910fd128f622a8902942b20bc80c4a138a2240ca0c2c08f041e06143028291199614e479149d985523e824dcc51125f5236e65b88da9357071c0e081a4910306ac4be47a183960cfc63742bfa7160afa36fc7a1168901b6036804b0046045405e806d8096144c12784fb0986130427c9117248a3a5422c86f900da17f41bb86de80db445c12784f91622061c0c88fcf09f609040259117049e13e45888e950a2613ec03688810f6d26a64d48f5b09363cfa4d4c4ad092e3cea4cfc90d157925461de80209293012c063924691f3067437c48f194d221244c1445f9e62335420e8f2e87af2e7442a8364849f02ac229845f0e1a070c972824f07ba0dcc8d3800503e21abc2898da50489093e12783db07ba3612127c0ab08a6093c1eb819b08a62d64138876f25ea1fa23b7c21701061dba471c3db07be2bac4dc8ae887af46dc0e4819b07ad22ae65b8116914747b4137451d82b2147244cc4c3023106d628381b490b72e8402f88b68f4b17049c087a50bed1bb638c870b0e2a1bb204fc09f15a5206e6af82fa8fcf3ff404791c48ccb057c33283928f4b1aa435186ec8f2703b4764478d861a33123bec611164209b23b5c9d910011d2e0e981d714251a6e4d48b208bb71c2419886e886af43ec1ab45638172221a264c5990b2e243c264857c8aaf08ec7234527a456113634d917c87b312e484943c78b7201c44788752878b011c7f943b5847a020a1d6c68b15290d6e05c82b88167239402d80110166064443542d9841e2d943be8585240102de04687930e96414c12b80b7075a2e5a16bc85f19a10b0642f8c0b14b10a8e3c78ccc850b28f45af8bc284170fbc39485f30bea3ada0c6c31d146904a61998c9281871e940d54097812e114c2b1820b249e025c395818d078a04a4801857b034a071c37886c701860f1c371418d8252158c22981aa818704a4801857b0ac60f1c061415d8b2e163c29740c3a4a20ed204bc20b0ac6025c37c406d86e601b41bb4097878e082c09490030e56158c04b85130a221bc4458866307b1025e27c8097078a0f1c1058129200615ec395856306e60ddc1ee86f102ba030c230415d8a4e2262061c18d018602f44308285249e121437882d702b90a160fe833282bb0d0c15c87eb003a508204bc3c5078e082c094900309ee15ec39585630db205bc1ad815d034a155c1428625012e091c3368ae71a364fb415192e0848f15ec16c4097a77a0d0400582c1113e16642ed85df0bae072c04b8ad3081e508417c824709ba011440d42858252158c801857b02ba)) (q (ReplayFast.packedGroup 6 0x141c9f2443d8e4e157c172897b12c226540aa843d0a6e2664364903e954318f48af86d904e2266c04187fd141a04640398c61191e396463c42698c7a0a84126915f218209a431e82a1049a43043d387b122be024496a82e503ae25ea134c7a70f622a84527872503ae0d9c1f14005800a09a2569c00515a5143e002850e8f4b00143d24a15800a285235fc0050d7d2c860028b20891300142444129800a04a2123c005048d1bae00286ea96ef00147c04381800a0e023eac0050fa92db60028e9281eb001407a4b69800a352257dc00515f52d960028ed096b3001468448e1800a23820c5c005031523f600288fc8a4300142904b55800a31d25a7c00527c520f6002883c89d300142744b45800a32ea323c0050c8d2cae0028c3088530014214418f800a063a0cbc005032d184e0028612964b00146f3495b800a256a2c0c0050b012bd60028d3892a700144a94287800a0a1a4acc00512b1255e0028956851700141454a53800a3f3a465c0051195002e002800a913f001444f488b800a222a51ec005277528be002942093fb0014a154735800a1cd24e9c00527ed273e0029016931700149fc494f800a4972493c005273102660028098923700149db48e3800a4e7243dc005250921ae00290e490cb00148b3482b800a21aa40dc00520711e6e00288648e37001480a4473800a1c6a0e8c00503a1036606c847326d11dbe04182208bdb4234002879b276d0d8e4c585ed06c6338a398c0051c1e008c7504693a4a21a4a397d3ad15711c6602392468e2f00148fb80d527ed074e0e98cbe8e2715f42ac8561023117c600985f08e1b16cc78b469f8782437234ec36b25a11a6e35c85f511ed19760fe911304b621f205dc1df0aba02ec8788fa5035517c60118a2e829b053444345c58aee15ec26845b186de294a29dd03f0d921b1481d44d998ca323224ac5a304c20202203c217010632d21e3c91b07570eac20e841519cd0eae7b4842319d10c964778ab9059d08be858812f1dfd088e10f8df908a6088c702821f1bf234bc11783ed190108be6d78227043e37e4592821f1bf20eac7038daf030a11046fe42238756381c32785e7064a08bc6d783ab1c0e0f1c6fe860504462d9469743c7843e11046fc43259b5e087c6fc83ab1c0e114c220844f1a5e37f47018185042e08748b88dc48447087c2298df8843f088c702821f080e320420b8dfb0bc63932111c21f080e0ed4640421f9b8a101c64083ab1c0e01c410f8e050446193c20b8dfb1b5e0f1c6fe842126d63804726844322b62cac24a4255a0123fdc12a421f880e320493a8dc5080e32046f4821f1b5e1d4c3bd8ff70a7617146fd88a506460c946ec84d90be216442d8881a89b300141d58daf0ea61dec6fd80590ba210547008de9043e3fdc8d28dd3114a0c8c1928dd90b2e174c26c82a723e20e4480b8fe48be300141d58daf0ea61dec02c85d1082a38046f4821f1fee22941928dd9234a374c19185f1054e02e434d90188be337a410f8daf0ea61dec7fb88a5064a3764191807108ae06b424a44d98756136470345c5880e4a4c64044d989b2226c1e38dfc8b6317d44e7453b9b8a0aa462e92931bf5101e6d784231c023b6c0388227111d0eae22a8451080e37e470180710c4a085c6d783ab0fd1101e015894c87cf00144a743df809e48b21eec25920390f6e43d889287270f0c79043579b7e193c6de426184b20e4c0e3835684931a7c34e8e70839b07fc7e341c384b209849b640ad815a1cba0d1c4fd169d00160d1800503e209240e1824103930fb412141c387be07240d181cd07ba0dcc4b281c327c2141457f85010a262eb20e1c3e707be09241ee83730f6e07240d1800503e20f6c38681c3048a114c35782a728021ce41e643e788a2068a0eac1d5263a27f2124c3df059d07261ef82cf034600140f881c9048a10042c78049243a0f7c38983db0e321c3438b87b7205e09bc150829f08b6031c49341c9834646a400281f107ba0f7c4b282cf23f6090428391bd1759068e0e4824903460f7c1ed83e723d2001411180710b9a2d642d883dd080e193c1b986970be220ac414878320a61d4c5aa440787ce00140f883db0e32101c0158af4880f068c1ef83db07ce47a4002822300e22d642d88b9317c231343db8ccb0fd20a9c230810d091648e45d943e784921c4c38687170a4624ca124c1a30bce00140f888b70346179c00281f107be0924167424f8752274a0d1c24f0b8a0f9c0e483df07b647a40d18c1916fa01c45ac83df0ede0a9c5e285bf0fd2332c31e8455203614ec60d41a3880e0a9c31e81a2880f00140f883db07be0a9c901801b059e00ac8a0824087cf171414e81c981560722168c02b054d093e12783df0b8a0b44015863d07ce473451e92f123f50f9e1ef901b07ba26dc163807116b2101c33c87e885a3171432e80ab07b60f7c150824d23d22db4785865d015611845ac873116d22fd41f3800516b21d4c3bf90530f021d3429983df058e01c4665893b2512037416888e31a9615cc5a24b6d8cba02ac1ef84610ab247ea5aacffd179d1cc60028b6917ea0f1c1f3c4b3174d093e5d8870d049e1c5c389893307ce14cc1ed83df0e6200ac98d473187ba0f7c4db82cf0ede01c45fd8b59000a07c412084070fd2122c6d24407800a2ef41928bc087cf093c5fd83e716ee) (ReplayFast.packedGroup 6 0x1d3c22e84a5a50e2d72046c271094e12b424d8455083631545c68c51007a1114623808d17e60a5c5ee831d183902362b8808d21461f943a791d508ba05bc1e28b628927144439688ae891315b429e441b895a12cc5d743fd80e23b2a1fdc43720022b3a1f9c07116e50e2e2e585710ade087402c8fd90f9a102a1bfc34910aa02421b1ce09083638421acc84d06b2108458f435986b2107420d8d0086b3209c7cc4347913e103a127c24f13050cf64de8afd05ca2bba0fbc89f211507261ae8347144d05f61d48d1882db1b2c23941298b72425c7ec40dd80920722042c0b90dc50136026848b01ba1cac7fa8015010a04a431e918d11620d8a094c72b0abe025c09440858e56157c04b80850253114474b4085812e013424581190abe03f4094872b106a03747fa8015002629fc27c86d90c7a46343788485249e14bc4a786c70d8a175c0fb849302da144427a85fd06e63f940e5821710f209bc042416d82da03f671080fc82db176424585150d5e17cc74480e08253157c39581290d9611443784129809a122c06e8ff5002a025c08c855f0e5605f41b1883502520f241f2894f265904a619e8097009a122c06e8ff5002a05f4009816d0abe1cac31e86f11b2e06a406e84f90a5e493c47a804d09163fd400a8013002215ec788812907e604dc1b881d104024a820bec097139a0d640be4363812e157c39589fd118e195c1acc63d07910cf6026848b01ba3fd400a8401012e04642af872b08a2493c4a78aa7277a3c4466883731fca0382134c2010e5d08267368e6f0a3239ca0a2c7af04850386616830d1165013606e84f9012e157c395814501c201347fa80110026005422886f911621bc4927852f0d8e1b2c4a783c902da09a40df918b041229a2134c72b0abe13e436381f70d9615f4094851507f6334423d833282531b1427c82891e9e12941f9836f025107de2ec8a2319a239440df857d0d5e1452070c45101c1057664388fd0bba4a5c43a82f10d9d03860a280dd09f2157c39586f10a5e1b1c1b185d701c2143409a835881c3025c27c814507fa157c242872b0de21b2c36280dd0a5e057492786c7067a0814244826906c6175c93a82170b9222c4191890906fe132c229855f0df2025c39586f10d960f2413886c7249e22c436c82a11f92481c1c5857b26ba150c8aa878b0e9a03845348731010e117469f40e1a2aa1e24829878b0552221c07081f70b12160c31685048a8738fc69d8e3b1c6a38dc2da8a7c83ef45540fb878b102a150c6a7808f1d4d150e2a2853d0ad6023c0bb8db48a0b1f8c3fb92ff1aa5122690c8bc71ec90e2e1c591551fee1dec21ec5bd1fb10e2e1c583211b990e2e2dc8fd90f021dfc3a690530c5a18146ac8dc91db2036c429437f8e5613e406e83fd0abe121492786f10d8e1b2c297815d067a081413483630bae49d410b86f9012e0f2436286bd116210f41bf84530abe1be404b872b0de21b2c1e486c714d2008c5e387eb18910dfe2f38271073a0c8c06e84f9012e157c39586d907ee21642f88b5f049a0a547b284f7239210fc1748fc908561f443d3837f071614142448c6318f205dc6524505991e2edc63b44898b723f643bd877f1fee414c452862d0c0a32c221ec55f0e56037427c852f0b9232bc6878d0b1a0e078c23884411a090e2e531898105ca29821b1c55f249e1cac06e84f90a5e0ff40ae86f1090a1b1c365833d040a17949f08244867b13e41bb826904120b3a134cd61067a008c4a7415d81ba13e42af872b0a26146c2288c3d0a8606fc45886f10a5e17642eb88ef0a0a1b2c8c592191212166a0a2c0dd09f2157c395814502ba144c2288c3d119214bc2f9837082bb051406e84f9012e157c395804d08023fd400984510df21bc429786c70d960f2453481e50be622d20a2c0dd06e6051402684011fea276c009815d0c7a2af20aec0dd11d213e404b855f0e561be4378852f02ba0e7436583c914d21224134414586e60ff40e48fe501ba13e404b855f0e5638cc1ce8071028a0d8c417838b087a12261008240887b26742fe80cf0a163c0c28684c320662a9a1b1c6f1124e18f455b8362828b05145f582ce828b07544db8965138a142c2d08145020a23c20e4c07d0106017c0e443ff8642374413d8d2c87f7157c395857d112a1452042c085093d03f652c86d7092e387a042c0851dc23c8a06ec3fb012e046431b855f0e561bc437c89610d761b2c04b83c90b86493c24283ff07f616442c7858d150e0374358843d18b201f206ec58d0b1e16442e186370abe1cac37886cb0df2025c1e489610d762a1c92788b107fe0fec2a881c703960abc0698703080e2a845a7848901fa0ba406e807d24c503762c6858f0b22170c31b855f0e561bc436586f9012e0f244b086bb150e0e7445883fb03ca09a424f8993150a293454880dd0bfd2a8647a807d0879154631b855f0e561bc437c89610d7615ec2c6858f0b22170c365809707922a1c2a8924f07fe0af43238aa70e5622c404b855f0de21b2c2bd8b2b00f92a1e137801b004610446e7902f154d292e04b8118940f0cb41c549618c6e157c37c872b0de21b2c04b83c908a60a822a8c5c307f64f8481988f5087b2adc4ce867703c909a631e8551154210f44b0826905ca27344cc496185ca264221ec55115421c9c31e915f087a2a1c50389911496))) (q (q (ReplayFast.packedGroup 6 0x16d411981ef04ae110c5d4807f0ae6310a03fc03d0b6a0fe43e387830466108c20a8b611872011c03f8bd1042e0a443d54257807a16d41fc87c310264f443df900917ba0c741868c1d1812217c488837904ae2fca0f7c27b071605e401e85b507f20c843e1881327a207bc2218bdc83df16d4190823317a105e61358179088207bc07f83e683df09ec1c5826b02f2113c2208c4727a22054425881310621b740f78ba9097e32441878c4b17a2310c14885871df10f9e5e88321175107be0bc826b071609ec0f78c4127a61fcc40893d1089e311a0f7c44102f309ac613838b04f62f240f78c2924b205e20f7c443185e4f444098831063a07bc1868c1717de24445ff426b871609ec2da85710c0a10dc3f2900b0e9e1e0c416826b17920a4449d820f05c618a2135c44f0ae210dc3f0881327a21cec9e98c5117ba15c421b87e50e9e00ec148832123aa2ebc0b7826a871709ec2b883e707160fec28c8c2f08822f742058c4687f70e2c13d83fb089e10cc2218c26886715c45e4840b8b6a0a449ea43fb8ae200f4253840b0886310c21b902707f61f9417187830f562f62205c29117b10e2e2b9838a84a715c42b7825287fb20ac03e438b87160f9c245827b185e106c01e93cf18a203c421d803d0ae2106461d80a507fa311a1c5c67904f616d41f38571089e11045ee838b188d0f9e245827b0b6a15c436e84ad092e12c41f3830f185211045ea838b18810f9e25184ad0dba16d42b88c2b08822f641c58c42861f09ec36e85330b6a02ac2b8830f081610cc5cc844107cd10ce2b88441235616448d98bcd071630e2205c08d18420294230430f8dba16d41878ba517921b7401d829123762d749b987cd0ae215bc02b822708161614094430f888215c41878b9907cf2ea41c5c29118050c3e2b88c91061e2f440388c02861f15c401d82911806312c1c58be72172107c5b0427b811a15c42b6827b186e0c3c2458be3089e316c2588bb5088232446278c5f011e4f6c21a430f811a09ec61b8441189e0c3c2e18c5f17c648ac1f3877a861f023c046827b186e15c42b684350fc21cec40993d318a64f7c5da830f089e316a1f3d00b279509ee046827b18ae108462f8415187e4a4c2118b6684f716ec046827b187e10cc62980a5189e08cc25683e6814b137420780a50af6227a219c08d0b76126c11993d3189e1cec22187c30e66316a13dc03d0b76023413d8c5309362eec9e9427b811a10645b3827b07cf15cc62d427b811a15b439984ad0f86204c29f816f02ee0f145da4179888630ba046c45108660234222850504f611645c18179174a115461793cb0fc21f7439d88130f9613e41f38c29092e4f4a1f3c4b901e2122461084a50912308461785450aa20f9a252c5c11866107c25243e7897203c42438489184216a4366860b21760f9c1e28c33083e2d722a8c5710ade1724205805300ae45045ae45458ada167c2c8854516ba0f140b785410db218fa2a2c5910b3e166420f8c3316ee4ffa244d1b309ba1664206443384f6141422285bb086608cc245849b095a115420d8c5101e2122461d91b309ba16642d384130daa2172244c41908774a1c5b1443384f614140bc808d08b22dac21984ad08aa2e32219c4330ae62e32219c5710ada15bc2a187bf0f861f2480587f1102610d421993d30a7a00242c28b890db2102c21d8b8484f71414228808d08b2100c22a827b0b7614641198b8d0912150e4118b6e8a33129c9ee427b880615b45c18c2b185e128c9e587e50fc21e0c409853d0db22f242de827b245630ca13dd21b0c7e2fbc6cd827b042e3432282c17908a211140468459170e309c5d4850508aa311a282c56d0e6612b43df87c30fe2204c9e9853f188205bc28c8c3908322d841e285048a3314645e884ad0e661efc3f893d318821f1c3c186d90876100c62184211896175c2fd921b042e40c45f8443b9b1a46ca0bcc451088a023422c856d02f2150c61384b30875150e22c808d088a11440bc85510b5e150c2b585510b5e05e42a18544861f15b49e441798ae215b45c18b87096611548168b8d0f7e1f0c8058813012a10d4219853f16ea021c300817904da2dfc1c3830f16f115462c1855117062e1c5c885c108aa40b45c684898f7e1f0c8058813012a12245ba86d9243515462c1856d0aa2309c21dc455205a311c21d87c28b0712cc2b5c4b108aa30ba2a8c5450b7608ca2a2c56d08aa4f2c3048c2e887705dc21d4543896608ca28cc56d0e6612b49b3408d88a20232119d3cb0fb64a3a112c2290fd10236119802b011a303c1388445184e4f2c28c87e4811b08cc015808d04e20892282c5bb007a0fe43df900b2796310c20a8c38844b16ec01e844507f21efc80593cb182200f42dd844507f21efc3e3900b0f064f2c1128bd0846709c422c8b830466141430786111b362e1c5ba8217012a15143f2450588b202341198b8304e2141448982170a85141622c808d046617042828b8300562e142a88f1b0ae215bc2898511167515462e082710ae215bc2fe85f7042e17242ec8b7100b2102c3e785458f061eac5b7423388b209c40468b8300562dec5c882330a871fa45b7450583d607a40128b7505562dc2046c45508b202345c1848b185e12c424b8ba50a0a30a228cc783179208962de82251a1914160788271088a309c04793cb0fca) (ReplayFast.packedGroup 6 0x27fa001c0e120ea3f42000c62f000217640338213066e0382000c5d9010617e403d806704260cdc0968323217a18bc0e581210c4a325c1388fd120ea350439782bb1af2093414b804f1cee036c0188e530cb63f545df848b1cd241fc3df87c70f821e743f8874f20a6000460a800308ba0bb4044817304a6073c25e80e91cdd05ce0b9851f0c060e0a397c5d9269a20822fcc07b0bb2019c1098337025a18bc0e581bf010617e44e981191d22325c017804f02de350467b8fd100e2036c91c8253148612922fcc5d900ce084c19b862f01c101ee2ec807b00ce084c19b862f039606fc7e880e12472274c129804f19ee12b40f2407b8bb2019c1098337025a42f4317848b01c2189403d8d6d0986170c02785f91af101ee2df80430bb201ec0338213066e04b409a862f1fa241d43c683f30f0210643e290b1251e35da371c9a9062e3d1a370c189032607422a3c511118502962a380a48daf248408c82228d7b1abc8e4844f08a625341e881ab0796057c046468fa0ee21ea316d3950bf918a6392872116a5040e1538624815b00e408180ac8c1f0074846460b807200cc63546098b82092a300c5bd0b6a3aea2ffcd21139d179685882408b77031c15045af808a0a9a1c1c15503761eb41c145a1838e3a6a148c5b90522332a2c4c5891cdd148601c81770a41162601e80e522f239cc6a0891f1cda00e4290403d807a16242278dea8b1316842c48c7e8b43020c10b80711b5a1fa42d084a71be116862b9803c8b130fdc2d0426d872209b211bc031172d00f601e8df708a216242d08c7e807b162463f8dad046e34b405a803d088237b22c4c083046e34b46f985891bee36b40388217030a37b4220888f1bd508de22c84531be637dc6d680711bd6010c2d78df5046e08a483692268b5f37ac038803d18fe0ed46e18219111d08de038864f046d169e92784850f3617da2d0c03d1b5916262288083042e11546d680711bd60bfc3f44237959e111c6f6412780e246941558126807b01c46f58227084608dc3f44037807a00dc0218c628b0f161c18b8e648b0f325c18c8c7889b33a3426c4585848642e4125458385860d222b8c35506a606b22b7c0ef186915b630283eb1fb204a4983877a83f717440fd456b9646279c1728b3c8317016c02e818a8aa3208498f454d842615ec595454581020f445a045438a86108c2108d248a873eb42138d028a8333ec467453f8e1e1a245b6453d896636e2292c2a705420f040cf942889730f3463883d082a74ee4532815286f70dec25c8423083a3822087c073021d148646c874723a9137e2908b4513fa24c426f85248a33036c6a7450591362a0c30d8cab0cd113be02391410d7e045225ccc83082a3212237c8e504290e06022902f25d211bc1c044a58b764d7a251c8492629093e1ce849b09124a8c17182e1049d126e31290dd059d12262448a4d07522a12244c3b11f3910ee7ed883a84fb415413e433980460bbc137433186620ce412044358af60742219ce711ebe3d8c6be81851ea5106e19c85e1042600744c540258552009443a440b8026358a03fc07f10190fee03f93f281af01fc06b43e780fe1dc21e2c07f0ee506ee03f81ba877701fc39e438b80fe1dd21c0c82b17410de60f689a4859342c434740a18142294c12240a1956e4ca40e880a101a909ee02e914084d718c42eb838084af066c47c42539ce60c3478242339af6349c16484ad1c4907be277840e83030dbc374417980e21172099c5d70266408a06cccbd014502960a787090e0e036204ac54d02c202360ef81a480ff01fc04a80a5011a113c5c6408d80fe02940bc8b6b011a2e5404a84b1278e11045c34179814a01fc0bc8b89011a2e5404a844f24b22e320bcc07f014a2dbc03f80a5012a12fc027808d172a15b4220844f170e2e349e686dd0fc2204c186854116f205bc92340a588a6025603f8179012a122c0528b83185e12c45d28bc9063a4adc60b40a5812a122c0bc807f095a106c5c68bdd063a4adc60e409582f2094c0c0803704ae02940468447012a316c0f78c46812b16ec1fc87c310261efc805808d0ada08cc29e8c4f0dc2025460f924b17f102960bc8253030200dc046826b04f6108c20c87f127a602941908be284f7094c0c080370b763ee2135c08d175e08cc5da425382f201fc0468b83186e09ac617418182f201fc0468181170630dc617825304d74f1c2238c2684a706045ae8179185e01fc5c184a30962125c6158ba504a630a20c0c17904f60604256849b083614645b18c5104a745041e2805d00b6241a0c0c27b02f202340c08c5b17ba010c0f7826a830309ec0468379008208cc5b3808d008208cc1c58c5f076a2fa402290e3187e094c3e48180871701140208233011a105c8718c3e86f309ec1bc808d17c62e645ab93d1228242e4407806117721f241298bcc86f302340218233176a2d9c187c0b3228109ee0bc807f171a12b412b804316dd09ae2238c46846716ec11940a58b760fe43e1881303de4f446288c471876029462a42578b7601fc0468b95171a08ce1dd93d083df483c9e6417980fe023422b8443172a2e0c5c38605279a402c3df882d205a2dac2a1807f094e2e2c5b7807f011a2e549eb87d316fd01fe13d85b5071605e401e93cf07f208cc3e1881327a201fc620844318a101fe1c5817904f6)) (q (ReplayFast.packedGroup 6 0x2c4407d8047009e012c0f8802f054e0b4430484f3272d00be0f88047005e09041b986af118507c607d8047009e012c125824505a200be0c98189033e03ec1e0801700260044588802f15ea176411d81f1055e137c0e841f181f6012c15081f11801137e11d8015002204dc00084931fc900be10b801505ee03ec0388047009e012c017801700260044125852300560dcc47f88a3145a1a5c10093bd06b21de446286ad25e6137c7ec890d061a1fa48be8f1485474eac151451b859e092c12085d9042913ce02382410022092c2ec821503e203ec12c85f502263e4c6c241f1808e092c00882410bb2085407d804b053a07c415a81190a8e254a0f8c72d01f6012c14e8011008e092c12085d9042a0b142fa8113042e01c40278017002a0aec3748493038e1b3c5a283cd033e07c44d48f4519ee223c97041f1862e35947a3934701b62c3a089ca4b008e092c12085d9009e012c00981131802074e2ac872b1e51044e07d85130c7a232207dc047009e005c00886250172074c31181130bea17cc0a78589065620bc394879b04da206c4e788af0a7e0d2c07d41138c4a074c36d86230bce01c4089897d0e9603fc4858ac50bf207c477381c1029e142c2c491fd09e507c6038862503a62b142fc86230bce011c1b9826d048207c498744f3a86e180a195c68b0bea1e6a0e9c0470c4a092c32e80470c4a091436d81130172013c00981d309ee1514382924d0f6e178428d855b1f96100c4e441d38c4a011c125836f048a07c41a280710db6044c4be804f01fe188c38984f3249a09b433e81d302460caa389c5130db7046404b865a8cbb0e543db465b8b12053c311462f8e1e31cc5aa833e8a9f01c42a7451b8576070404b8ab70a36046201bc03717a6326c0188d448c5b1ca445c8472807300e401f803b1a6900e66a780391b75177674b83d084a734c46a280391b6108c611882528a1f1ca4287414f8ce62b140a79193075719e455e414f80e225f408283bf0db21cb41e882230232144c1d58105077e269c1ae93090e421ee43b684d7135e053c4d685298a0222b21d5c119178e239436c83d100e225f405c8073222e450496d85590f6e1c4c67881c10a720af415d8869277a14a444683aa84db01c42ee89a281a3189405c83731dce07f423d869501a20ae4239861904d9188e03892c71431180e0388abf20922b5a2fcc7250e462b0a2eecaab05ca2ac22c4c0711369069e0ef8561034d15b60aa91328a9f41f4552451f81fe14cc0bb888089e303742288049244232dc22984f1054e221c3db4145828a020a278c2a701710b662dc82d889d70aa462e428f851e3542272c06b11d5130626291aa88d7010c40b418b8982062a22ec5dd09e10f6e08c9257007909ae4fd8119007908de2ae913884630d1418b86228243267428580ce804f048466f802708a211aa013c12119be08c4013864d04d508c622e8e711d8a08c43cc862504860f6c79e87530ef63fdc11b87b688bb08c431284551ebe085c2288f3d00e212b47a6423184e2009c118845109d6115479e8f4d095a3d7a118c12119be009c275851f046208f49de845c8463147c0908cdf048608c476282711ce2139479e802709d63d340218f630b7207842e8854f0ada3d4a2a7c02709d609c473884e51e7a1eac3bd8ff71d8a22941918c5d209e147c1218237088e029c3fc90628a3f04840418cde89d7085c6c188d10f3113960908cdf08d70f6c10b91710f3111761ed8a16886705bc85b426ba77a285a11bcec50242337c1548c5d04634a4c7a44121846e114c0908e711afa01bc752823104d63b8c22893451e790e0e3168c0084d7048413582971405048603782370242085c1ed42379e7a08dc7b0806f083204847a48ac7211509ae0378625042e090413583db1e7a4ef4554426b88a208dc7b0806f0c4a02e440c8ea5042e39c46be80271e7a16fc20c91ef1e9209ac90d8ee2846f0e0c7b185ad00e210942198f3d1ea6114c11b8d7c8707187c1c190668867109483843db88a6113c2208432870711447b14121824211447b184411ea6337c1c18d7d016a39c2090c12119bd0e0e66f845302433cf40138419084a3d249bb8f6081f7048457040f98b723d0a001c0f900060bfc22984510882113c07d8588800700742a7803d05fe000c9708e69216246c426988711cdd0bfe190803c81f300f407c85c326a603ee07d80e081f31764245854f007a00540008ff526a60bfc07c857705fe07447938b5b0ae62b82176ced308d63b1a128c573135104868d78b5a8007325c73884231cd10006000862f037e0cdc03385d9039610a409b800305f619842c891950bed000e0df81cb08520bec2c885110bed0006000823d0c5e1764074800302423c0c20e93bd1cd5048607080eb23ba1b6c9704003824218bc000823d01d203842ec830d039e3c0436d8f03084635b42e193df009e000c275865d1f41073e0708419083a35b48e48f02800704843178001000608f407480e100ce072c0df81c503d21cd45b481cf0e2a1c4441092a707b62c1c69441cf861a0384075814d009e33dc21184191e06139478041218c5e000411e800302e6038403881bf0396019c0e287b703fa048439a417381d2036c6b3830d1a8104860f889631362268c1288493136503a63c68c96800718bc07080eb000501ee40e925705ca) (q (ReplayFast.packedGroup 6 0x640bf8ad7029e1cac06887b682ff2b0c50c810d02fe2b7200cc0190f6d05fe372867303210066312801903fa02e415e81cb067644543879113223a043456e867315be025c8fc88d2821b189400c836f0d1602e488a87b6803318940a7809700322b0c0868a1907222f0c36b410d86e6067200ccac3073a053c04b897d0e5606741a280b903ae0f243658473003214cc2ad854b15a22b6c086817f0eca1d9c40387b307c64b4437e8add15761a2456b4019829e06741b980b90e5611cc4ab86870d0a40fc3378403038200643db414f95be053c50c419d943206745618ab106a209ac561835104aa2b5c28680270a16124c56e425595860d4428080270a262b74561835113622abc565419d9432025c0a78ade832325f404b8ade81c303840c3c3170a7d02f632a8b18813302645488a9f05ca266204cc0a5151e265c1728a9c80db181c48a82551059012e2c18090804306440c3806d009608e411d8021265207f404c833280430674010919106e5012e0c3819100960ff4036824508a6012c223802103360fbc0ce8191232215f41b987090e0e21dc77b80bd11c244bc9ff903a80db0ddc010808300da095c229835884af02f4010819b07de061c0c8804b11c2227c8828e91235a03ac7fc84132742462c1b8406d8bfa00840ce9190804301b42e68515018e173422c82570d5e012c036819b07de06740c3819109f6114c22386d5068e274c312836f048a099c010406d818e01b22e6c0c700da012c0c885cd17ca1c5a2e6c04b220a14448034021918a0084661890d15a90a8e41f82a28b97172c2e68ed4875f0a7c0cd82a0872f00b40ff888687230ec41d7897c81fb0fc490f80fc85d30ba42b980970d5e001414385791d2d0ba603886af04db1624339814f1435001605c80710da61abc2fe93ed24ea179c27b857b0af2001456285f9072e0ba41c88933066209b43358622872f02e436986af27da1edc2bd800526ea0af40e3809b072e1c3c8f046d3a6ea361a34ec31720c50a3e14793408adb0ea42b6451f8156147a30ec6d30c39135e1df84d688371c2420d465f802233e20e6c011039919561898dd684a7195412946298e4e18a211bc1df046d0fce01a83f288ef076c34e40f5839603d2014c02908ed029628680a489d3197c27447138aca1daa386c8251f5d1c167f884d0850713dc14146f792362d6213fc599121d02de13f80b68dd735cc5e346db862e35b2264c70709911b3e1a28e8883531ca40d446bf8c6e1baa34dc3ef129519d610e870c8cbb13dc653462180e21e4230ad15b171d15063968620853b150452240f5837e03d20c5c0830bc2450402f82430106178489180972282017c30a86bf0166062c02d8cb7053a1844041867527ea3ec230ac7a5048517862f0914111ca1afc01584788bc3130c6c8453f860a0c646d54523807a0c8473a450591ca004c538435f981a283218ac3cb012e0f22188c35d06be292210fc3150622087a248c319062e36fa23cc65b0c4a1edc24881fd08f1124605c8013110e03bc43f44798c6218dc04b87b70c4a02e400983ef245a21fc100828b06e63f42151c49119f907760ee81d91465074e008908a839f185430c881a8227264454282e5151103ee10b82a2805f0d3c336401783962e7a009c113009603ec017804f002e00ac53c801303a60462089c2cf002e044c07f80130096011c07d804f005600bc00a82d108f2073c19a8523284e08ec1028505277a0d62282c04f0096004c7cb886d0b8e141423041cf99a2073a23ccdcf0b3e32aa0e7c2cf06de09142f393ed14d2073a1a0c8d110b1005e08980170d1600bc49c8118802f005c0488047009e17f408983410cd9005e023824b048217640898017005e11e4600868b0e5a04646d385130d3511e607d804b054e044c023824103fa004c1509427049600bc00b84790e5a17d408c93c50a26185447b4479848207f412593ed14d24baa0e7c9c512ca2bfc0ea901b09aa0d9438e91fc822703ec023804b0022073c23c853f0482092c2ec8215022630040178a788a7f0dcc23cc5e101f6013c0158047039e11e4122872d01f6013c025802f0232144c29f8a791b2e268223cc5e1039e03ec02780170bea17cc352802b005e046423c8a770f3511e608c85e101f6013c02581cf0a460b4401586a5002e0f3425c88d71a42221433484bd08f2180e90384608bc31cb40e780fb008e012c00b80110482092c2ec85f5042a00bc08c81130a2629e431a88f68a7f477c1ac45198a3232920e7c371039d0a8e37b8fae839f03ec02582a30542011c027801500220d240e7878f04420b3c12c82f7211605cc4cd8991131e3d9c175864f1e0d073e1a480fb00960a8c1508047002a004429f93ab04420b3c12c82f701d205cc4c8898f05d6394c0e78f008a7f0d24023804f0cd90a8e02780fb0056011c00882a3059e013c07d802b008e088429f82c505724d3c502866c8a7f0b3c02780fb0056096414b8d84805f00bc29f80170026004458880fb008e013c02580150bc20dbc1688523005648e41e081890326149423080a103fa097421f914520560d0c0b5809b0e1615f22f0c047048207f400b801300222c448fd80970a8b19e480d453f802e004c0088b1109e7079404b86790ebd00be04b801700260044588802f09bf1d7c0f8c67903c900be00b80130022) (ReplayFast.packedGroup 6 0x8162fa8fe483670f0c0c4c5c127f61be20bfc26305fa217c90c802314d2115c48184cf23f505b62c885d90e5217d485e90892872007417e86cb078618ca0a9c18911e607a42ec817f22be05b411d9271217a3fec976815311ca0c2c1bd416d831223cc0f485d902fe1cac0d985fd0416080c102816d06ca3a8a131c3c3074e31c2105d1df1fca3a8a0b6d0b124e605b465942058bfa23cc198869521620c020d9c5f50d6a06463459088831317642fd85f704160f0c0f487df131205fc8af84570c2e12d40c4821523e62174070418983d217642fb87df0bf6262419585731a5105fe2e1844f0b4d04361e190ec81fb025c08c872d09f2024c74b903f249e0e4c36386c503ca0fbc442836f147a03f403d835681fb22fc3278de4813f34a435a88bb0c5a1212049d41b03222ca404f8093168e04343da875d147627ac07e89ff2649024e07e817f1692032c51d80fd14da0dbc08c89ff161a0ec4049822307862c6a0bfc0fd14da4c243da875d147627ac039817f06de2c34091890082ff03f4065410d8e4a03f487e8a6c81fb28ec59489eb012e2d248b6835d0f6a1d7452b8b3f0a8e19cc5a340cb823227fc01e409f86ba28ea049c15506ba075c1d8812305d60ca41f186fd0dfe173c2b64081996e2ada015c4b709ba043200fc451013e02042af80fd012600ac52580cb156a08cc00f82e9055a0a3425984b1288e099414640cb8126032a00fc10d09ba007c1b9409f8102157c04b872b01fa024c0158503047e08e408c80cb156a08cc0d687b71b0e02e44318c59285a21fc54a809e819700ac55e408180564e0407e837301960d9c46188f507a2020420681b2819703f41b9872d00561a9c3d2851109ee36349c08093081a05fc1e583d102be077c2b0845904c60f648fb82550e6a032c04f83d3121a00645648aad16862b320bfc02b01fa0dcc049817f0102046403d822282ff00ac9c08511081a1e9404981df08b2098c87f8da512a103f6049802b0a060dbc2a780fd0a0600ac39586370abe05fc37a82050d96364a07ec18901fa04d434a8503012600ac27c82690e56025c31b86310abe1b9c35f83c9088a15ec84182d304da07f447e426d8d2a140c1b7816b04fe1e1c5b28c0a84d3140c1b7802b050e03f409a809307960f440ef856122d6116420589ab23ee450493180d4831303f4049902904e6217c9868549088a420a07ec50306de024c01584f90a2a11542228abd046603f436a8118812700ac2818559088a0624174850d0a26024c9c0840d04d21784267881f10c509a655b87b6831300ac134818908f23652134c02b1b1a024c289801e831300ac27c850304d214342018d9503120f443188093110a3efa0c4c02b1186077c04b818906e64e04005912e84d311142ac802b09f209a4201903b21063ccc0b083c884d300ac289809300e209b20f5c3d103be07aa049c64904d20a1c281804d07ca024c817922522c20e1c80382550c2a218a1f2c6310c6e01343248269050e1b9c2ad84f9012e1cac281837307923304643844521060f940fe845c87cb1b9c2a9855b09f2025c13f82450e0a134c8a042698ab619246b483e50c6e1a6c36286cb0c1a140c13487b68a07192431244ef80c22db2108c2110d960202269c01d11ca1c12251c5c3227d0ff61a28587062e0c646d984191b610fbe36386c5110a0a221ccc119103a00f21c8c39100ee01d44b74391932a01cc5054325a6ea08ca131c45908aa164c0d241eb8ace069450e8a7a803f007c0158403064a0dbc13181eb06b20e4431884f91b1d0e466c6937d0c7e0e441cc9011077a06ca1c8ccb70ddd098e0158403064a0d9c2f986a501722c9200fc02b08060c9400f83670be649d43528631164a4d8413182c4803f00ac192836f08060e4422a81eb0676007c2cb8fb6803f100c31f93611b1e167400f8279164907ae0f586111b1e486a1c8c1e90bc606e4051861105150c9622a83910c4a13e431a863b0c721cb433786b9038223441924391805618921b3c8a10dda183440d93ec86034bb4751830102a50d7e9f385e486770ae415b870b13bd0cce855828483070a846c340998306026494d41838c4a02645068a9b0a0e2a8c04c80971536293c31e818307861cac199853711622a7a199caa3012e293c5448155141a2a4c1ae8183073a45343b4875d06be29d20c1ca931546025c5278a0d01320ec436b4099941a060c54e850d013226741b3850b0665026604c8183153a1434a1b81bf009a025c34492fb249a1714472908a830702640c1835f141a025c527804d0a66134c19d899d0a2614ec31e862486772a4c1d8850281332a4c0c18aa30676293c29c80990e420cec5278a0d024a1404179433b9532266c8c98a0d133a0d9c2858aaf153a143419941838722293c4cd8a99019a0b3c2ac848b00e2189419d86d9009a18f48c6808306be348c24487fd19fe28a40c143918ab2464c041835f06ce0ddc670433b95460cec54f8157152624a4506433b8ab2266c0528a9d15320cec819840501b6020c685433b9532029454e899b11222832199c377004d0bc63428668859b004400d820710f909be47884a3130d09ae7e98aeb059a2752133c0132209095e2cf82f104dd095665b84ee833b193c0c8c071003105fe1f78946829f1b84472410d881a103c2cc860e81a3175c6004019821a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e043e285bf00860fe425284a719e233bc0bf800483570c5c64c41918ae633c2098c191026104fe10f82291931043e2d990651a1a31aa072c45308a2113c2208c6b19ea08ac67840e389fa21ba058c1c914620d2c58240318916208a007d2051829003600684511d0d00360068e8109e23264007841d084e39ec10f81330945003e0068e8109e232640078223009e12fc8df802b884e087a007c61f001a3a042788c9901fe04fc00784bb1d061be436e845303563b3c500400f801a3a0425580ff089e114c74181ab1d9e187c36e86f914dd003600684531a850036007821f09e232642288441089e3a1c73e8e830b5a18140158bab0b221b7420f8e7b236639fc00384970cb21f8400688370bd219ea015c4511d0e110473e808f089e3a0c2788c99006202ac1118ecf0056038c73f87470eae039424c810f0161003e8e4828f08823a1c2da91c90446170c2788c99006202ac73e802b07d6023c3028e7f03ce17dc90a84a30b9238c49ae81e3001d079e35783191ccd00ae7438e7d1a86023c25b81e7087200ac28b821f237e005424384830a224ffa0f3cd431cfa023c3f2874f02f100ae015894481c7181404783eb0062402c00384391cfe145c25b802b261a39ec72a805703ce038a147c01f129908ae0c28cea843f087c1478f8b070615cc520421f8726088c11580ab043e3cd400f8f8f1d0a0a3c7c583831ede0a9c312821714aa12a42b98f8687273a141478f8b07063dbc115821f1e6a007c7c788db1f0e020c10b8a550916123c8dd8f82851f14cc1c18f6f045602ac10f8f35003e3e3c742828f072633cc11383c887270e9c11183831ede087c1c98f34874f087c79a801f1f1e08ac055828f054e147a1c1c4411efe08ac2788cf3043e3cd400f8f8f016a3a12115c3831b15087e1d3822b1ede087c742422b8752114c2278f8b09e20d146c584411efe3a141158184875311447c743a787520e9c6ae43c987ee3a147c58f4b0fd10ea61d481030707114c1c18f6e87530e9c1a2822b08b23a142288f6f0b7e33cc6c580711a1a1e043a684451efe023c0bc43a7868a3ffa1c9c3f71e96007c9118f8f1d0a3b3423587c70f061d4a1c1c4591f1e16dc22b8f8b07ee3d2c1c9905507050e4e0388457088e11647c58f7f242e3e3a1c1c8231d0909f613e881682f706ac0bd807112f90dfe23984e309dd04be00e812f08250d9e17d88fb1d85097e3fc82a104be2ff20afc2590782057c86d8665164d0d9612c9415266d035e08283a901ad0cd619a8c83095633f219ccd99094e502219ac4a71911061e0c3853d1d1d0cae00f838286530d1435b8090864b0f342d18222861704145264305943e041452d423384660792057c3c3015d0c0619c8dce85db17ac4ce42d3993a197475a42779472009a0aec27702b90ab62e185f684ff29e41e8427384ae336417e426f8baa174c4ad938084db004c0f642699086264a116c5ad006201c45cb4187894e12ac6d8417d879a13c2086c01302322f940ef8716817b122c52f848b021a02f40be8902821b1edc33c901b0c7a042c167804d021a19bc2468269037e141c42f8de105d626dc1b7885482fb19e4026901a817b09cc1aa8aff08d247ec4b2817d012e02f4137867d09d208b41a283d682fb15148fd40bd8f6e3d743958473263e02f4299863d249d02f604b81d504da11a427b88e712ca144457f8355024a02f40c3814a817b025c13782cf0f6e1d643ad87fb0ece23040be89b704d20dbc1e180bc84e7144452f426d802646b2135d1cb1ff20bda134c26b15d2322c1358b1484cb108c0134263804e12ac01e420b9b52282c1ae8a8c813f1ca404f42079dd2129c491420580423b5a0f4c01f054d06ce1828e5e83131b840348b1082ff007c9fd416d85da00f20a9c0e50a4103e62df80f8825b17642fb80fd806e1704000823b06ee1abc0a940518b2a0fc40788232806f000411d8189006e01442e085fd0e5206bc19a8657057616044ef4051800200dc19a818905621604000823b0b8617048af85fd035e014408c8013022a04bc29d4051847606bc19284d103c900de000823b06e100060c485c30b8207a436c827100a203f410b823d00020aa40fe81ff006e0a5416280c5017e00b400180f11a364b8422b85a513521fa476f4037800203f411e85c3006e06cc2c881fd05f207fc10b80510b5609c40968573211625049708ae71fb21e043e287330db504b69de8ea2800306cc2e185c1000204b41504001800203f40d985c10b22054c070817f05f100060288001031206cc2e085910bb248640b68485067e0854031c063029d05b68af858f0b82115c5e38a6881fb06242fe80510b8617042c8915f139a020c24980fd0ab6120491c85871eb20e4207ec493139a121481f89390cc604647ac80fc80a306cc2e185c104160a84102805103fa04b68f4855f08c101462fe82050b82082c15081890366170c0f4915f0e52020c0b6868b05620abc12d82070d6a04b408c80510fae26942bd8428825b1ca434584730d92160435a8263025a2184009850e84c70dfc3178fc2840b08141a4420b8b82082c13181fd02a605fe0fe85f50b8617042c8858f22be115c0bf8485207a0cfc28a812d139a3b5c38242638312082c1da82950b8617f40b6868b058a081c06280bf06f20ff2105c189052a170422b924f1cb6) (ReplayFast.packedGroup 6 0x14600f805103ab1a2c8ca41b794720464199802680a3034434693ff003e1144222845500a2207c2638199850a09da0cac317063236c208dc0130235032646f835d019105ce0068e7882cf502c1364113929a3614083c0130cbe07b206bc0370bf902ae1bb8037859e00dc08388c2806f189401b81130156007c53c40ab82ce035c08380ab0c4a0f0c400820703c9059e08980ab006e0b44312411381ae041c055845709a208ca06bc167010605cc08380ab06b218941fa811327421ca406b82b882e7004c08380ab02e6045408c85771fdd05ce01b86a5020e02ac009801f0c4a0dc4916811502321c6c7f7801708ae0a820b3c01310a1044e3588d9707ea1a241644107820e144c2794107822602642408195019e00dc04186af0156284c28981e5020e0a32089c03706e200dc3578083032a1c3206bc25901ad02ae01b8113133e02ac0b381730d5e22643864173806e044c00f81670d1618940b9845314f105ce0b9924c82cf025c8c984de815701343af80ab232607c2055c0990226033c05584f70a02059c8978e4111e902ae01b8113019e026424081050c4a013400f8a7901560754127875f0e3e0d140cc902502ce0494456814b05ce2a2c3ac81b70aa906667208a131b4505ce2e181af26de155c40d85fb05c60af412c81c10991059e54782e5132d044e1b8803681af0e8c31283cd046900de01b88930c4a035c15c82bd04b2072c16183490c4a361414a81732262044a06bc0d70c4a00dc449868b059a11ac089c6b70106033c56082b281af044c0cc83490c4a00dc14488930026059c06b80c702e7020c35b8ac102e60de44c941998c4a00dc14488930226004c0b380d70d6e3fcc17881991c720f3414b886d035108d60eb823483332e6c39483cd1b09059e99b825911ca3de40b3815581de0e6a089c0370d6e0a243128113266e033c1a48ac106f20c2c01e411381c2035e17b82f9003a3092025c07b007900de01b82df1a5100de0678199006e189415c82bd049a09640e582c300961dbc04c8489022612040aa80d705ca3f8216fc199032a033c041803704420ace2c3826906ba0de20ccc625006e0d94067819906c2281402586cf0f7a0aca0ccc1df0c4a00dc1b2819912320b0c159c1cb11de191a0ccc199012e1d7c312803706ca0b7c15c82b70c82174c06984110ede0264089837905661c7c3608a8105ee0be4433847f151d0ace04182b285bf020c0cc86a90c4a00dc1b2820d0ede0ace089837915020bac1348cc4841b2bec1598a3c8333189401b83651a520ae415e81c70382072c1b483490106033c013862511de07dc28082f925f6031c16f8173132d00de31285d9269a00dc150819900260ebc05f88e50bb208349d5826d0681066631285d9269a00dc15082e1017e0662170c625000223420ccc6250bb24d3424380370332038415083cd018a21cc9d5801d11de0bea0ccc5bb0c4900de24386250bb24d3412d825d04b20ac4157829511de0644723803714f21234070841b10be0be432382cd0332422c2678a9705c1123600986e10326019c46544878c4a17649a6849b281638e44a68fd11b0a1a1400982cd03d90d0634587a085c723bc1a042e19c2e079216fc2df13ba0b844f842df85be0b8c597448192f60b94526437d97ca4aac08c43798132033c1728379012e1d7c1d980990e4e0b9427b85110a26265c4ae81e486f3144c1cc42f3819e13dc04c82cf133a0ddc048872306f20b94339875f012e25ec08282f30dca00f409189970a0a11ec4c7437981220ddc0418b350bfa09a46714235859e096410f8005046a007ca02842508a23afc796899306ba033a11ac099043e193c49a82a683af001411a821e82ab25ec4c9898f02aa1c9c0eb83e305d60df2106c2b70576083438a837888ef008428244738476493c15c446b80261f5c0118378869b27e44bc850b13a211ac1a689f913ee215c34085eb0d4111ae4fc839d0f76278c23b8978869b0d344fc445d855e21e2214c3071bb5103637d819d117d102e7eb8fa2840f42ac42f820688071b7472e418989f20622139c4f904e50fe627c852c813f13e404f43ef89f20fba1cbc4f9072d0fae27c862c87cb13e42ff43d789f216820aec4f902b90f4e27c849c817713e405d416789f2059a1e5c4f90dbd0f2627c8a14875313e47b243a789f236821c9c4f90d7d0e0e27c852e86c713e445c40a989f202a2147c4f912850a2e27c889c84fb13e4427422b89f20a2a10cc4f91111079e27c8884839313e436641ab89f218e20d1c4f910c100b627c802c832313e42d4417f947e29240d18b4a82ef27b4285896e82db1cb43229187038221e42fa92c2827f00f40b68d811e8a05dc4c2410f9bba0d8c20a84211c31040e309843e81cb10b487540058206339c002845119e90016002821f0c9e01c42d6810319ce0394635844f088233c467586051ffa20b4419900b0e9a001c676888d04462c2430591d4820732640388005027e0fdc0728005043e043c3c087c514820644072873318d50396072845319cd039664c8005043e08a4038845919ea1eac3bf9053088e4dc4675404380861b74256827c800b32640028ce701ca114c228821702050016002807119320fdc18b8cd50d5e33bc1e384a7061a331c3f484e5043232b2002cc990bfa085c0728ce70356335411d8cad0ea6)) (q (ReplayFast.packedGroup 6 0x11441f68ebb1d7a3ae40ce864f08a6353c15380dd275209549f0905f1c76172c6dd80391d3a014c0f183e9001e12dc7568441125e3a9a007c4511d76024c0568740801b32940bd91c91b7600cc06b82170b8601c42298451088214646a78ebb0c023a9c60a808f0526003c3a38749001a1b64805809d033210e474e85790a2e015c03c813d1ce60ba435782a1055a249c1c7868e82f73ae43a0845308a2353c1168eba81d715ec00988e5022a03b40758a2e8267324425184bf0265006e00d932082eb109410f4077932601dc4b541138612001207cc2d7205100be3c7802e81e7044c7e840b780e20892056cffd14d61f9c056882c807f08241038043007e020c65b80f323f6297c4b284930e5a141c2f68251004d00fe1038e69008608242de92931e6e02dc13885e701060ed465b82171d8201642e880f909ee10ac3ec876302ea0aa4404803f007600f49888d7482eb4abc4b240f9810632dc2ac80271b2a004c07c81df11a903e6273857d17ee1c2c0a640f39cd216f411e8ec1042e02dc13882a925263cdc02c85d1101200fc01d803d1aea031c38c8cf6816f189405c823d016e03cc7a182870b8209bc11586111b0d03ce05b8e690432189411e8ec1042e35d430f820f0ef640247fb82811dbe03cc79c8461052205bc2af827f0f6d03ce949817a816f39a410c8625047a3b0410b8d7500763cb40ba8f4301f2083c079877b0efe3ce47fb80b725263b7c0bdcf3709d6226a0bac45508f205ea079c42d0c3e0a44230816f02ea00f42ac80f2843313ec01e838106363cb2104c207008639a47ff82fe840f0374021c04319ae392c64b8587041231a430f82190b72010c66b8207098a12fc6708e4919ba110466d8605000e400480942078086335c1038c911f5d08660218cd708a60b52104c04308a6335a103c04319ae081c2298c68840f010c66b820919b6061410342098086110466b4207889e3382021c04300163392021c3f700860824670861f192e0b5410382188087325c021831d0009010e2c38c970412338492580431971082622b820907ee08c2104c20908ae08cc22183f70c3e129c29880268467115c6348587097a41fc3df84432016336c04784390a2e4c34074420999ba123c1044219895a0862118c61f19ae325c16a8207043308843f4420798d2187c64b82d5043200dc2fe82068433335c10b820f0fd21e043e28733094e3384104c573004d081e9de866c83eb0dbc0fe88b7253907c604b8713002620020f7c7290abe0fac37840bd817a2592099c19902650486383812081f7072c07d41e587da1aca0e6c01f25e506ce00d865e834b00740e6419985b6128a0b8c0371339057600f8dce827f0e7424a41218e2218ba07dc06503dd03a66b280e881eb007c34f40f3808e22aa061cee70c4902a61768098809706f4295400b80a215e407d800b00961e9414386e706c624ca025c00b0b821144222845900a215e42bd857301f602a400f82970c6a03cc80680c3156a024c0b891fb222645cc0d280b1009503ce05480510316004c19591872209002e0288579003e002c31d863504fa03cc00f80510af2002c31d863504fa03ec14b827108a2111422c857b0ae602a480680c3156a47ec0f282c5042e090c0fe82850efa057c09f40c381f602a4028801f035a217c333857103ea03d4639815c801701442bc857b01f602a406185990cce3634435809713c247e41c4800b0241030e22280510af203ec054869901861b9c04b86370c6228ac8fc81910f0e222c090c637003e18c41d3809708a2116402885730242020c8918217156a50bc4c28285123e0ffc09f4121803e3332061c0fb01521a64228845900a215ec00f938107a2002c0618255199903ee00f80fb08f2253207dc01f129a02a4133863b00a2144c079c051003e062c32588e905e5030e02885730af6025c6c680c28153014400f84510af23f4407080a90c7a1b9c04b912301e6143428988e3050e3332079c01f02320382054c01f00a2115411880e11fa211142bd845908a203cc6d291f7024209c431d8635052e004c4e980a9038e03ec28d873f058a1c0c66680f10bb21b8c1fc89e9016208244478cf68243007c07091f700a2369422887a52702104466640f380a2144c00f80e11fa20954028832b1582161417940d1a3ee464c472405182421704028801f01a20664694919509261a1434389c900e21edc07987a902ed0666068812100a2007c1438fd081a304842e0805103320cac60093ff01a2193400f8fd101c205dc14b827b10b24f0426a4199803e46543428687043105de013869d03650486028801f02423f4412a80e08243007c35b805104963ebc4ce809904920bb418b893681e70aec0e0918680a3014407982fb0cc2166400f9195180205dc121834f024105de02880f305f6166400f8661232a30040d681f1003e3f94013805f20be45041b684cd012605dc17289da81e701440d6801f002a03bc0798199196e1824125864b0006166c90e8206833303cc00e8051275606b4077834909da007c35b8263127a0662103d0ab016103ce228805101e632dc00e81ad040e07bc1ac420781e632dc00e8051035a007c1038ea301a2503c8d7420780a20d2400f8cb7048107c600f824b03db0ca4090c121004d014600f80511c161144222845509c2207c26383f10331) (q (ReplayFast.packedGroup 6 0x1c44b1401b8212274a000c55f00161be400d863d003600bc3738001017207bc1c98514805f014400dc02f017a006c9d480c1277a013406b8358818302f400d802f04764ea49de804d06b102f60268097005e000408c801b27524dd49de80ab80f60a3200dc02f017a40fc36386c5003614740f380aa803702f43958097005e273481f86cb0af61444357804d0182103c00d83468183171c1e940bd805e0004395837706e602f42bd851502d61bc492786cb0fd6497c1608731196e07dc93140bd8002292c395857d0382020492782bc810302f48fd402f8002025c08c80c1009a0004395802f013e144407a402f81023f94060804d005e0004395835301e903060408001050a15a410540818002025c1cc80cb05ca0f6a017c097005e15a402680c1025a0354100800114bd00be040872b0de21b2c4e6804d01ca17f4041802e81cb1cac04b809f21661532040c0010e5602040df81cb026a0cdc2be8515207e06a42b490b30262493c36386cb009a0f2407e86930575035639585c707050206242833f0e561bc40908001139a4c340408083009a240c1c8820b00850206242833f0002273498680970ad201340ad8515036d015e2f780a88003156c3958097009a015c00a8023003a3fbc2bd85130a1a039431e85df0f2e1bc49278f2b0d76000404086f701aa1c6ca174081810204b415c40e5804629cc0058f2a80af013402b800b01c9015e026872b012e015c31e8ed7178e3caa07ac6f11eba240a072c55b0e56273453b84cf12361c1206fc3191b79034e1908e1080b33fdc8048059024d034611d821281831cac74b40bb812e015c08c4003847a0cac90a93ed27fe08ec001820303fa1edc15082a700ce038481e90b1050605dc1ec80130fa611840b4920680cf0c04150400380e208f419593ff0476019c17c800318e22aca033c23b27fe17646ce80e1017608540338062817708f490a93ff03fa08ec05d8043000633dc20c93bd25c20c34780400385f63f9c00140bb83fa3f9203ecea9061a3c7a019c8e32046365a00bc0d12281004604b85890ebe406c06f801709ee034c0ed807d0aba464c2868b390c520dac008839d07824b4401987b50f621ffc3d380bb018e0f5c06086e101fe355a060d1931672157480d875f03be025414581a5049a15ac8608d15169902ee06f809701a6076c03e919316720dac2c4875f2036005c008839d25a21ec43d383c10066002c00980c10542025412690c116a20b944f94011801615740ef90f101ca05340088013017503962ae81df0e2a1c2c06393790dd644240818edc80fb005c07c809720361444819872d01be3d44069875f042e16240ef800b01ca040408880f506ba00f4357836f018e0254150813d041a32dc4318483009201f2069ca4705ca25e203eccb70542096c04a872d00e205bc03e888301a6017438a9279031e11847fa81e5106a127c2d5859102ba0c346658dde827b4a741068aa702731abc0704111802e03e404b800b20361d7c2c481df0026046c4e98cb702130ebc15782410d5e0912080c09701ca406c2c483c104b2098407a8949054903e604b8b3901be19dc7a8401781be025c2c4801701f204041e0803311860e741888b3906e618a41a68027007a0b940ee8a4716260f8c09c82eb2341040680d875f0b12077c07a80e50aba1ce405d90f10e1600440a640f5a036162411183e1073e00f407a803281f3005c06f809720361d7c2c480130ac246448c4831106e61c243858027029a0444078890502fd005e04b901b0ebe16240fe8561002d039607282e512f2042c4f740e5948e042c04940178be24624384870b22b20ae415e801704da0ee414a89aa81bf025c80d875f0b122cdc51b89e31f6a2c8c0728b0b03fa037c4618b3901ce03e459840df812e162480d875f01ca2c2c0fe85f1018e15840ef80df02c2025400981a31f5607447f583d70e1e21da06fc0970b12039458584f713c62cdc59186431f6a00cc1ea892b125a28dc038816f1666056406f81251662151c09e889481bf01cc06681d9223e0f9c1dd838b08621d743a887ef08ce10240a480df0202042439b40e5812e278c59b8b23019a190c2c48fb500660f540638561146e07643af82170246051c0aa80e516661b0c0ac911f03760fec21784310f5a1fbc233862105d60e12072c4f7012e28dc09189e3166e033432181d9012a03fc009834b1f56052c64a80e50eb10556461879f1671051e51b812313c62cdc06686430b123ed401980c703b20554599809501fe0d2c17583270f461d843f6814b028e10742334155946e048c2c48fb500660f542b089e303b2077c0ac81bb07ce1e8c3ff917f1672464c3378547165a13dc29a8b30827b0d1404b901b0ebe2ce41b9867703fa2cb4591855d012e28dc4f181d92036162406383d7057a01cc380870b03622cc2056c559003e0a8400983af053e04f41e680ad047606bc2ec801308ee04540b185c31fdd04f600f80ab0aca11ca056c2b9056e3f1c38881c702a9023e03882a7011e25f41df858904221bca04ec785072d023e153809721fe0ef202bc0970aca1cac0058e9680730f9451e400180720a6c14a80010a2601340f8400181060ddc02b88e9158200041104057859e0bcc53b82bb0382500201cc63d26f500ce58b89d705ca2c72007c07b0742088a006c00d00e2) (ReplayFast.packedGroup 6 0x1b6406f91930095037e33c833c81ab288406a8ae506a24c243da875d0246270c039890081ab288439089c301aa01cc33c8627067a2fdc345893881ab0b1c05d836f0ce62c02064ca03018b006c4a640bf9b7a372c10d8c8c817701d44c680b385ca0262053c027003600f204dc3af0c49005600a809e810b007c39691910bb9005622780a7010a02cc04d80e10b86075469481ad09963fd400a872d0dd102ce05380850136170c1f6801f0d56113c05989250282175c15081cf032202ec265891b08ea4af205dc3ed0136021405989250b86074c7fa40b388a6113c00f80a7010a026c2e182a7054231c40e789110166132c4778ff506de3bea053c5c307da4e5c9f693ff0946021404d85c307da007c053892501670bf417c885f002a3fd4265845b0aca159c153827f00cd029e00f84a3010a026c1f68925010a026c3468c7114fe116c2258a66810b0fb405985c3272e021405340b38136114c357801f01660a9c0008579055a0a842e18927071e1a3c04a83cc81670ba404285c307da4e5c053c241006d02162e188d1242a155c04d844f08a215a405380b301c225348c883cf0cde070404240b38136155c1f680a7242a11442e188d108a60a840708c7101c24654342868b08ba4a4428d40a78aae485422885c311a2113c2b484530bb2026c35e80e1054231c40649297139d026e2e1809b014e234204dc09b013f000432d409b9922027c00f809b0166114c150800123263d5c1e6827f284e070c40d40b3803e114c153409b813e4ffc05685c3055a1754402804f06e60d0c1d4809b178e025c97540ad803e486423b8c70813f170c1f69397026632442e184c123920fb4694809f00a246548c984e70d0a1a2c0d581c108822ae430e83cd0b462e7422f40a7a392485411d8d291176170c9ef80ad08a23f4417880a7249649040f340ada42a32448c983de814f170c260823b2392485404f88bb27be32442288fd105e2079c8c9872d11ae1772050c313000a108c18b817280ef271c1d989ba8037006c05d865a8037004c03b801b0b0a0284053924b018e38ca053c0770036161405682410bb2002c05091c900263eac15380030fa61e4c35186a90bea11841fc80a7020502b60c580b28143028408c800b075d028628980a100160ebc07582a081434ffc8e480131f56006c03b821700e2069488982c522823f946ce8fe725c21f4c06586e30fd1006e00d80bf0142130c8e48395021902860628373015a007c15080d50782064c00987930fa602fc03b84610a4a028405381fd27fe068c90c81d107ae05aa06ac0130f261f4c7d5801f1132047c30140ad817e01dc010924b023203ac0569262818b0dcc05f801f00ee085c03882a708a6008423b820510da04642bd8e13088e1be424580eb02ca04fc2bc87e908f6037c9588004817f007c059d14104aa02cc1534077806e0ddc06b8ac1006e0bca00dc0bf0a2647dc8a0810d006e144c000865b003601da05fc51323ee3d3a055cf7b1f1206146c4402b80560012048c0cf0a45020618e8ef280f70c5c17f401b8ae6114c2bd857908a2006c228845301020df42c78baa80370004153827f0542006c85a813c80ef000439685110a2615ec2b9807700161abc819929d0482006c07083fd1c2e3f7c3be8fb50ce22b9a00dc0130036046203bc00b0a261444819807b0ae601dc230407b818e01ec08c828c80ef111c15084470af614448198513240e091494e81ff055e01dc0558013022e03b439a407782c21cd404a4033a62e0f4406280bf25d600cc0d982ef005900ce7f281ad007a133c03d40258002009401983cd07a20e1c0628fdb06e60bbc7e392ea806700940638071003200443399232804b4c5c396807706e206b42cd8025118619bc22981bf281e00cc03d837b047e043a012c07722e6091c03b8453039a14441b88ad30d5e45cc00082450122009415a81ff01aa162c0cb82f481ab04dc21a40918e5a15ec3ea4077933e0cb494c803680eb024406a807500ed024601b809081bf0afc12c883c8123020c1bb8091008503560b880d5132602640b880df151e28240738a8a81bf05c434b8b350bfa09a40418d1d0a1a19dc54640d58a162822068c6fb1132064c261804f13a5033e18b80de80af1a5c02b40cb99ee1b6c72b40c987de18640e489548183150c60240bd98921bec2138922809b095424882ff1ced012e1db8b00805f012c000896b12ea0134017807112c6032c4b6855909ce0704005851312be0ec44b280cf02da25c481984051f7a3dd432783cd1f76096486285f3034a0cec48b80d11a51012e05e896e805f00bc4b9804d12be14e4060402f805e259402580c1800225e2025c975009a257c02589770bd603044b884ff0cfe19444b540c1814a0302025c5490e5a00dc02585110afa11f40df81c110f226e42c685f5277a3eda025c96b0e5a25d44b686430a920aa4138804d12be25c4819840501ca03542f381f512ce012c3dc80c92611012e0958683080a200c3f690c709b6118c27b8469085a012c2be40d592ea25b4321871f01aa194a072c9750c86145c026895f108220e43f687a708c610b43ca908321ae25a206ac6dd12da10142a48fbb0bea19e44b784e7037a07043a188788197000494a40c18cf225ba026c0bd009a25ba05ec0010cf225e2026c00112f2464c3398976805f)))) (q (q (ReplayFast.packedGroup 6 0xc3469582d90ce618aa018c01900760542002c0190076001418d830718f900ae00c803b19464b142128efc803300c4229801900561894167800b054231c412d807b020e44c2015c019006200540338370803300642298030803301c401880150076092c00f8063054e006410b808f043e0264027801b220a131401580508133193ca1940638062018c229809880c700c400a803b04960914196804f01de006c2b780631f1a10ea04cc099000207ac1d585888133026401880150076092c122832d003e097c1508c7104ba48ec2c888451fb5026601880150076092c122809701722b4c7ed4097865a281c00f825f05420ac44ac40519f0a1104055404785ee483417c4031808e00c401d831d044e0012018c073012e0144018804704760264077809b0026158a04dc0ef040a0b4204cc31d0642088a04bc0470076025c18e81d6812f01cc01880470076498c12281ff012e44c43c2826c80a300c402380c500a20264312940b053e09640794099808e03140288031007609040ff81fd129a36140778167002602e404e4031859e026c2458031008e02cc133848b01321abc52f40b38062011c01d8245119a3dda04dc031013603bc00f80470166081404740b380e2085c3f480470136006c01d83c7006202cc11d80ef1ed602dc7f3859f27fe4d843558180816f00ec94c8bf6816700c404d801b0076091446683588137085c02380710fd2063204cc31d2219025e01d831d146a05d400240318062011c062805122ba1eda018c2cf008e085c038894d012e03bc3d580130f0204743e28030812f0c7474540478136011c04b9131035a006c04c819b033e057c26383f11579026e02380972262006c04d8099033e0f04042837280c73f9c2cc9131042a43cc031409b808e025c8b9803b059e2da40c98047012e3f9c2cc803b08de090204bc097008e1414023801b00264414028819f0166026a04bc0470076026404b819f016e07f412080bb23fe0d6a05bc0470132067c05b87b70177006c07780ad1eda046a05bc0470132064c01d833100360144120926d066e1edc1368b21075d0266282804680cf0cb403a404780f6011c02ac4570049011e023807b003e019c02a80d7042e08ec0388183122242ac3f4406780aa01ec02bc6af27fe4fb49ba801f03060e1c18a82f905fa019c00e908b05821454000823714f10156023807b003e015401d80c1108e0c8426c8a55066a109419c405580e2011c03d801f009601544668a07065a20844ac4055809600ec02a842500ae1fa419080be80af122c48e8dee80ab00ec77880550fd208741908c7a80ab122c48e9350808f01ec00f8f0b008e0fcc3bd8ff7044e015c05d80d70476026402a80d70476007c0c1838712220c5426690ab23f60b2c05b93ff1186000425c40bb808e034c21383211c19015e03d801f1e16011c1f9877b1fee089c02b86af26ea4fb49ff809900aa02de0c18387062a0be41918067055207ca02bc0d3009600ec02b8245140e0cb40dc895880af015c0b840998642371a025c03b1015011e01d8321190500ee025830f008e00ec7e8801f24ea0a9c047821f00db06741868f0c808f00ec278804b008e4414036931309f501b6245804b0036014401d8071089201bc153808f0fd23dc418b819d007e49d410f404b80760c74224807109e206344a6801f2866223c4e59275043e067422b82d08077095405b804b08a2005422485bd00761bec45f819d0c9e026411c8321061a370405d8d2b052a01b428440bb80e2112468682d90efe19cca08403b816e012c01d845b004900ee025803b00a7114465b905f00b602ec2c88667127a100201dc04b08a202dc2298cb720be016c05d8591009240bc9f086670b3e0f2c9d4805900a600ec00a81e118da0c840618e231c3238ac6e585d108e2110470e40c3800211240ce864f18e20c9400886730dba0b6469a40bb85f6373c0614059933e0bdc1c381828077012c22880150b7a01c422488bd00763434190877b1b9a38b470d8ff70cea01640fc82a91baa0c8c12f81a0816f037402540b39222131a025c04b04aa40bc00580e11dd249d450888630df6103405293a902d6122c05b40a58d5a284c052404b889201cc05980bb07022e8414a81a5009502ee224800b04aa01ec0388253087a1dec7fb80b3196e176c9d4902f06e6060c197838712220bf418a859904ae0aa472684f501761ddc2668a390fd2344205dc00b0a2a0004267855d14f102ce005825500f649d42e393a9196e267c8b982fb05ee167c1c38183174220ac422857500490296250936b054e0a84a13837e80ff03841aa8ab480ef01dc18d88a880ef10a41114075880e01ce01b8001133a1d540598074805f00bc0008af913760b1c05d80e3067a287c0398af1014a2bcc03b919314b62bb42d881570a72033457183bf00fd01de01780d480e700bc4dd8077143e140409280df03b201cc7cd40e3800200bc33c8af881bf1d6457680cd0aa901de06f807702160cf206fc02f143d01de017807701ab2bdc017800125cd01de0179193060900be017804b80024baa017c04b05ca03540008077005e076c1ae916d0f6a1d7406f897f2326151c19e89bf0216038a06fd16d0f721db41ae804b0e4e041426b89c1036a0cf40528529137d0356000804b05ca271a025c04b00022c0a025c0d514ba) (ReplayFast.packedGroup 6 0x9c357803908a600ec01ec01b003e0a9c1228097277a2a9a01dc03908a6009c357801b06de007c10b869704e232dc81793e120be03ac15382a100b6017401d804b05ee034456c88bf0c9e356c414844120a63ff406e403b88a6007c15082a70182255c055838d086900e601386af06de007c2e386ad003600e412282dd016e028c0dc886b019a044a01cc01b004e0dbc357801f0b8e08e465b803910c606b417b80af18e2115c02284cf01ca03f201cd02f003e0292013c04d007e005403e802701fe006c01d80a6804f013401f801500fa00e4013803b8086105494980848073013401e803f002a0314354813900a2090406b84af0372032c01d803880a3005403e85f50be6085c65b902f047a014481687bf1fee017c9498c5d0109017e028800b01de0aac074829500e100fe026800b00ee01d4125807b00be01bc0a2864f04aa00fc06990b109ba12bc7ac8092809b0134076800b053e01e408d80f2809b03b4026803b00fe0ed404380f080ff17d400a80bb048206ac12a8493127201fc058403b801617d401d808f021e1a2c236829504aa07148ca80010ae6023408240ed809a03b4345926d02020ed42a080f0820317d42f99299196e40bc07740f1802a026c00d810081df002c2bf8919008a0424150408789260d7a026c04d0016017e125885b054d01360058075049632dc12a885b0542017c01d804b13ea0bdc043804c80bf002c125885b0542095403a805f205e32dc08e80ef09720382077c00b0542092c02f83c101de03c42cb858f0212038208ec3c3075a03c2018c417009d00ae0158031043d00fe03d8027084200fa080c3fd01ad010e021826500f900c620b8030810f04043278303010d04463868374820f0bdc088804a81cb02d433c80e480eb090c03a4067821a041a017c067005d046e86e802e81e703cc0174005800a0b4a006c0050019045e15482ce8227117401741118552102a087d29d005d043615492ea821700140c34109855209ca083c27f005d041653c802e82070aa42924101800a0d5a07ec3dd005d03e62f8802e81eb00141d240f18552228a077c2a9255503b61548b9c81d7001475e40e98552097a073c2c5005d0396154901a81c70aa434840df800a0a7206ec0051449036e1548caa81af001497040d5800a229a069c00514a1033615488cc81970aa447340c3800a34fa060c2a9284d02fea16802e81770b2c01740b9800a4eba05bc0050ef102d615491fa81670aa457f40ab85524b0204ec005253d026e00292ec81334474017408fa22600ba045c2bd005d02260028db0810f00147314085800a39aa03ec0051cd101ee0028e7480f3096c0174077800a39da038c0051c8501b60028e9c80a30014717404f800a36ca025c259005d00ee0fe802e806b001471b4031800a39ea015c00502e500665f291f72356013c44682790b1a0a3c2094009800a36fc75d8eb11aa6054c75540058012001400c803b044e08a406b8464801301cc002c03b000a092c00a801900760c5c19080e90196108c0534005803200ec0028009005600547098113112e006c028402b863a087a004c01f00e2085c00c802b0096006c0048035006201b421189e4806b006401d8cc90fd2122c72782a280630024015804b003601c410b80310fd2122c22b8fcd01e20fc2018c009009600ac10b8457003201c401a924b1c2a111c3fa86dd0251002600f802b1e1601c410b8019001235c40188019007632a406d893f08861b42018c01f0012006401d8031195101b600c8e268013012c10b802b0036004c00c803b001233246338a55091646b41514009842e01c400f802b0096006c785803117da14cc01d8bd31fb21e043a68745073a0064714807701b602d40bc93050012022c0448079229a110c09d81430ece308c1e240318056085c00f804b003601c4002803100263c2c01d8bd31fb21e043a6801900da108c03b8179083a49942eb908b1e4e053c04388dc80ef00646b5406d8096085c00f802b0036004c785807100324b146a68e610fd2036c772848b08664c12018c03b003200c4232842300320c3478a404b805601c410b801900960c84774888f061a115c6f1404b803e01c410b801900760c8477488bf1892223c1868de31a5602d42218dde8057114c00f8005002a01b4025802a80db0064784402b802a00ac00d801f00761edc000827f156e23b48c8404b802a00ac00d804f0076091403388ed000a005400f80191d66012c6cb903f0dba406a025c015061a00ec00c84651ade4bac05a861700f900c600c8efc8057114c00f8005002a012c018802a8097006497c4031802a00c400c80b508823552015c0191a6d001600c803b0056012c036801900ee1094002406d8036018e709811300a3108c776404b88a600ac00f801903d20c74036402b807600640258051005633242108ca28057179c213802a80a3114c18680510096179c01d80630f6e2adc476808480c7007c025805100f6013c01d85e7048a019c031407b803200ec6338ca30a4e334a033c01f05420abc14c8865000209fa031c04b00a2223401d806280a3012c02840638bce091400c841f084e3e8478c40518b66007c00c803b117e248c624844d07e5012e01d85e7048a01442f3801b277a012a028c01b003e085c229807100763f24913877f20a6006419088bf0c9e)) (q (ReplayFast.packedGroup 5 0xe04180018006000400d8017001600549ff8009001a02b4031400d81920284021400b8006002c15380090002006c22980de8013002c153830f0001000e00480030002006c00682550009003600b801527d2026a004c0030002006c004801504aa026a004c00104aa0912001c0090002005c00680030476066c925850501b1003600082550036004c12580df111a27640738295005d00260008255048a422c0328069029d001e99e808a8003002422b8017000e003419580010df2003c086811a801f002422b8017000e003419580010df2225c00a93ff10be0bf455a84cf01ee069c0074001800e0054004800d0022115c00b8019018e00041e1810c80330a5407380251a79000600083cc802300340038241277a03c2006c009002e001c9ff823f01c2115c0068007018e08fc4a680e1002a005c1e18032801b32dc17e4009802e001c004832b05420a9c9f693ff002a003411d801104ea026c0ae89110046007407d80db017d00460038009001a08ec00b832b054e005402b8d3d06e6334430a400d800e005c00182408013001c11f801727fe03840058cb71b9d001e0038453004e001c00f800b0942027422b827110c601540158081063e193c00c8088800f007c010800700120914002806b216202f400582a1065a31c408382f9008e198401440098042001c9f08053141d001e00f803d0042113c006800b003e005c138823927c203ac00488bf0df6030c56c864f088203743028ffd105a3fdc8058007086e10141b9816b0a1a0c8c25b80b303f600d2004c02100160a84227800d054e09c4638891101ea0004220817d00221b7400440218042037c06a8061003e08e400582a1054e042c5088911099a03ec05a80be80430084013c245277a02da010c00b054240bc15380170ae6118430d843f00020254033401f84960514125885b0016090c00b85510542092c2e380e118e2007c06980cf032a0c64018401fa05e178c65b894f05ee042404c40198172105c027806d0082100a00bc037004e00e40168017002a08ec11f85f30136007c00c82d0803f0084102812f0231006600a801f1e4e00648fb908a8033004c0978115020603e40c44017805a00e400c8017000900660138039005a00ec00c8ba300260dbc12280e3014601e4117403b805a2e8c01c80de805b00e4013836f005a005411f86ab013609d41b381ad267a21aa016c039005a00140168039004e0dbc12280e3014642c4025826b017900b60168039004e0dbc00f8cb700924f8450781ad05ee0bec638859108b62e02016c03901aa00e406f8039004e007c11c8cb7205e01840168ba10b5e007c02c8a108073) (q (ReplayFast.packedGroup 1 0x2400d80df000a22349d0811701f6001a004c0030012005c00085fd022201ca004c017000217f4004801b03d9002600b80010bfa000c7d780a90121) (ReplayFast.packedGroup 0 0x13e000c00b80010bfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32064 : (runProg 6 (evenMask 217) (s32064,get4 s32064 0) p32064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h36 h58 h76 h82 h88 h90 h96 h100 h102 h104 h112 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s32064 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3721,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z950,(R Z4920 u76 76),Z950,Z950⟩,⟨(R Z1762 u100 100),Z6414,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2700,Z7123,Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4004 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1086,(R Z5236 u96 96),Z1086,Z1086⟩,⟨Z2130,Z6737,Z2130,Z2130⟩,⟨(R u63 Z3025 63),(R Z7243 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z462 26),Z4450,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u26 Z1290 26),(R Z5506 u120 120),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u36 Z2251 36),Z6845,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3237 63),Z7569,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z695,(R Z4756 u72 72),Z695,Z695⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨(R u49 Z2511 49),Z6979,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3495,Z7718,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3771,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z976 24),(R (R Z4963 u76 76) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u36 Z1832 36),Z6535,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2755,Z7159,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z233 65),(R Z4072 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5310 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2147,(R Z6758 u82 82),Z2147,Z2147⟩,⟨Z3096,(R Z7263 u82 82),Z3096,Z3096⟩⟩,⟨⟨Z512,(R (R Z4541 u96 96) u120 120),Z512,Z512⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R (R Z5729 u96 96) u103 103) u120 120),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2338,Z6878,Z2338,Z2338⟩,⟨(R u63 Z3268 63),Z7610,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z717,(R Z4784 u72 72),Z717,Z717⟩,⟨Z1502,Z6122,Z1502,Z1502⟩,⟨(R u113 Z2535 113),Z7029,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,Z7755,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5045 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6607,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2806,(R Z7189 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z290,Z4164,Z290,Z290⟩,⟨(R u24 Z1184 24),(R Z5368 u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2175,Z6790,Z2175,Z2175⟩,⟨(R u63 Z3128 63),Z7333,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z581,Z4652,Z581,Z581⟩,⟨Z1392,Z5841,Z1392,Z1392⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6905 u82 82),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3328,Z7649,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R Z4808 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1534,(R Z6186 u82 82),Z1534,Z1534⟩,⟨(R u113 Z2568 113),Z7055,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3635,Z7833,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1058,(R Z5127 u96 96),Z1058,Z1058⟩,⟨(R u102 Z1975 102),Z6713,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2953 113),(R Z7223 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R Z4303 u120 120),Z406,Z406⟩,⟨(R u24 Z1200 24),Z5417,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2219,Z6825,Z2219,Z2219⟩,⟨(R u58 Z3196 58),Z7426,(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4734 u72 72) u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1408 26),Z5999,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6937,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3437,Z7679,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4857 u72 72) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u24 Z1617 24),(R Z6226 u82 82),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2635 113),Z7102,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R (R Z4926 u76 76) u96 96),Z961,Z961⟩,⟨(R u36 Z1772 36),Z6435,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2719 49),Z7128,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4020 u72 72) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1090 24),(R Z5255 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2135,Z6743,Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7248 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4468,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u58 (R u26 Z1295 26) 58),(R Z5606 u96 96),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2258,Z6851,Z2258,Z2258⟩,⟨(R u127 Z3249 127),Z7578,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,(R Z4767 u72 72),Z703,Z703⟩,⟨Z1479,Z6079,Z1479,Z1479⟩,⟨(R u49 Z2519 49),Z6987,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3501,Z7725,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z983 24),(R (R Z4988 u76 76) u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6547,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2776 u38 38),Z7165,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z244,(R Z4096 u76 76),Z244,Z244⟩,⟨Z1129,Z5325,Z1129,Z1129⟩,⟨Z2151,(R Z6762 u82 82),Z2151,Z2151⟩,⟨Z3114,(R Z7269 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z529 15),(R Z4548 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1364,(R (R Z5735 u96 96) u120 120),Z1364,Z1364⟩,⟨(R Z2342 u111 111),Z6886,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3291 127),Z7627,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z721,(R (R Z4791 u72 72) u103 103),Z721,Z721⟩,⟨(R u26 Z1506 26),Z6139,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2540 113),(R Z7038 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z7761,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1021 u88 88),(R Z5056 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u102 Z1955 102),Z6618,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R Z7193 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u72 72),Z4202,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1188 24),(R Z5390 u103 103),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2184,Z6808,Z2184,Z2184⟩,⟨(R u127 Z3153 127),Z7343,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z587,Z4676,Z587,Z587⟩,⟨(R u26 Z1396 26),(R Z5851 u120 120),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6909 u82 82),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3373,Z7655,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4827 u72 72) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6195 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2594,Z7060,Z2594,Z2594⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1071,(R (R Z5145 u96 96) u120 120),Z1071,Z1071⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R Z2961 u122 122),(R Z7228 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4326 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R Z5443 u96 96),Z1235,Z1235⟩,⟨Z2231,Z6830,Z2231,Z2231⟩,⟨Z3213,Z7444,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4739 u72 72) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1412,Z6030,Z1412,Z1412⟩,⟨Z2393,Z6960,Z2393,Z2393⟩,⟨Z3454,Z7688,Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4884 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6287,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2655 36),Z7107,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,(R Z4937 u76 76),Z966,Z966⟩,⟨(R (R Z1814 u100 100) u103 103),Z6463,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2733 113),Z7134,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4032 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1095,(R Z5263 u96 96),Z1095,Z1095⟩,⟨(R u58 Z2139 58),(R Z6748 u82 82),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3061 127),(R Z7253 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R Z4504 u120 120),Z492,Z492⟩,⟨(R u26 Z1299 26),(R Z5650 u120 120),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u112 Z2274 112),Z6859,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3254 127),Z7592,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R Z4772 u72 72),Z708,Z708⟩,⟨Z1491,Z6091,Z1491,Z1491⟩,⟨(R u113 Z2527 113),Z6996,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3519,Z7733,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3814,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z987 24),(R (R Z5005 u76 76) u96 96),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1886,Z6558,Z1886,Z1886⟩,⟨(R u102 Z2787 102),(R Z7177 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4112 u76 76) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1168,(R Z5349 u120 120),Z1168,Z1168⟩,⟨(R u58 Z2155 58),Z6771,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R Z3118 u122 122),(R Z7281 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4622 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1371,(R Z5742 u96 96),Z1371,Z1371⟩,⟨(R Z2347 u111 111),Z6891,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3318,Z7638,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4796 u72 72) u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u26 Z1512 26),Z6158,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2544 49),(R Z7043 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3614,Z7783,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3860,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1044,Z5076,Z1044,Z1044⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6659,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u24 Z2874 24),(R Z7200 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4262,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1192 24),(R Z5400 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2188 u122 122),Z6815,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u127 Z3164 127),Z7357,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z591,Z4692,Z591,Z591⟩,⟨Z1400,(R Z5867 u120 120),Z1400,Z1400⟩,⟨Z2381,(R Z6914 u82 82),Z2381,Z2381⟩,⟨Z3392,Z7661,Z3392,Z3392⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4837 u72 72),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6203 u82 82),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),Z7070,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3652⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,⟨Z1076,(R Z5191 u120 120),Z1076,Z1076⟩,⟨Z2108,Z6726,Z2108,Z2108⟩,⟨(R u58 Z2977 58),(R Z7233 u82 82),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u65 Z441 65),Z4350,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1274,(R Z5458 u96 96),Z1274,Z1274⟩,⟨(R Z2238 u111 111),Z6835,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3224 u122 122),Z7458,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z680,(R (R Z4745 u72 72) u76 76),Z680,Z680⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6039,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6969,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3460,Z7695,Z3460,Z3460⟩⟩,⟨⟨Z917,(R (R Z4891 u72 72) u120 120),Z917,Z917⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6319,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2669,Z7113,Z2669,Z2669⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z971 24),(R (R Z4949 u76 76) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u36 Z1822 36),Z6502,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2744 113),Z7142,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4048 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,(R (R Z5289 u103 103) u120 120),Z1112,Z1112⟩,⟨Z2143,(R Z6753 u82 82),Z2143,Z2143⟩,⟨(R u58 Z3073 58),(R Z7259 u82 82),(R u58 Z3073 58),(R u58 Z3073 58)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4528 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5688,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2300,Z6870,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7600,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z713,(R Z4779 u72 72),Z713,Z713⟩,⟨Z1497,(R Z6103 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2531 113),Z7006,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7738,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3826,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R Z5036 u76 76),Z1004,Z1004⟩,⟨(R Z1896 u38 38),Z6571,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2797,(R Z7183 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R Z273 u38 38),Z4138,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),Z5362,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2166,Z6781,Z2166,Z2166⟩,⟨Z3122,(R Z7287 u82 82),Z3122,Z3122⟩⟩,⟨⟨Z569,(R Z4632 u103 103),Z569,Z569⟩,⟨Z1382,(R Z5752 u96 96),Z1382,Z1382⟩,⟨Z2358,Z6899,Z2358,Z2358⟩,⟨Z3322,Z7644,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R Z4801 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1516,(R Z6171 u82 82),Z1516,Z1516⟩,⟨(R u49 Z2548 49),(R Z7048 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,Z7789,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1051,Z5087,Z1051,Z1051⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6690,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7218 u82 82),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u24 Z359 24),Z4286,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1196 24),Z5406,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2214,Z6820,Z2214,Z2214⟩,⟨Z3177,Z7373,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4724 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1404,Z5982,Z1404,Z1404⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6924,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨Z3432,Z7673,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6215 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z7096,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3660⟩⟩,⟨⟨⟨Z162,(R Z3986 u72 72),Z162,Z162⟩,⟨(R u24 Z1080 24),Z5206,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2115,(R Z6731 u82 82),Z2115,Z2115⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z7238 u82 82),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4438 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),(R Z5463 u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u36 Z2244 36),Z6840,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3228 u122 122),Z7481,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z690,(R (R Z4750 u72 72) u76 76),Z690,Z690⟩,⟨Z1447,Z6051,Z1447,Z1447⟩,⟨(R u112 (R u104 Z2497 104) 112),Z6974,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3467,Z7703,Z3467,Z3467⟩⟩,⟨⟨Z941,(R Z4903 u72 72),Z941,Z941⟩,⟨(R Z1737 u38 38),Z6343,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2695 u120 120),Z7118,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,(R Z4921 u76 76),Z951,Z951⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨(R u49 Z2705 49),Z7124,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R (R Z4006 u72 72) u96 96),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1087 24),Z5245,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2131,Z6738,Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z7244 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z466,Z4452,Z466,Z466⟩,⟨(R u26 Z1291 26),(R Z5507 u120 120),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2252,Z6846,Z2252,Z2252⟩,⟨(R u63 Z3241 63),Z7573,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z696,(R (R Z4757 u72 72) u96 96),Z696,Z696⟩,⟨Z1471,Z6063,Z1471,Z1471⟩,⟨(R u49 Z2512 49),Z6980,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3496,Z7720,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z977 24),(R Z4964 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u36 Z1833 36),Z6537,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2764,Z7160,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z237 65),(R Z4076 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1126 u88 88),(R Z5311 u120 120),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u58 Z2148 58),(R Z6759 u82 82),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3105,(R Z7266 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4542 u96 96) u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1341,(R (R Z5731 u96 96) u103 103),Z1341,Z1341⟩,⟨Z2339,Z6879,Z2339,Z2339⟩,⟨(R u63 Z3269 63),Z7623,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z718,(R Z4786 u72 72),Z718,Z718⟩,⟨Z1503,Z6130,Z1503,Z1503⟩,⟨(R u113 Z2536 113),Z7032,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3578,Z7756,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z5046 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6611,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2814 63),(R Z7190 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4168,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1185 24),(R (R Z5370 u96 96) u120 120),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2177,Z6791,Z2177,Z2177⟩,⟨(R u63 Z3140 63),Z7335,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z583,Z4656,Z583,Z583⟩,⟨Z1393,Z5842,Z1393,Z1393⟩,⟨(R Z2373 u38 38),(R Z6906 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3352,Z7650,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4810 u72 72) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1535,(R Z6187 u82 82),Z1535,Z1535⟩,⟨(R u113 Z2570 113),Z7056,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3637,Z7837,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5135 u120 120),Z1063,Z1063⟩,⟨(R Z1998 u40 40),(R Z6714 u82 82),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2955 113),(R Z7224 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4304 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1201 24),(R Z5432 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2223,Z6826,Z2223,Z2223⟩,⟨Z3197,Z7429,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4735 u72 72) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1409 26),Z6015,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u112 Z2390 112),Z6943,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3439,Z7680,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4858 u72 72) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R Z6227 u82 82),Z1629,Z1629⟩,⟨(R u113 Z2636 113),Z7103,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z963,(R Z4930 u76 76),Z963,Z963⟩,⟨Z1791,Z6438,Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z7131,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4024 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1091 24),(R (R Z5260 u96 96) u103 103),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2136,Z6744,Z2136,Z2136⟩,⟨(R u127 Z3051 127),(R Z7249 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4472 u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1296 26),(R Z5607 u96 96),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u36 Z2262 36),Z6852,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3250 127),Z7583,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R Z4768 u72 72),Z704,Z704⟩,⟨Z1480,Z6083,Z1480,Z1480⟩,⟨(R u49 Z2524 49),Z6989,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z7727,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R Z4989 u76 76),Z984,Z984⟩,⟨(R (R u36 Z1844 36) u40 40),Z6551,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2777 u38 38),Z7167,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z247,(R Z4098 u76 76),Z247,Z247⟩,⟨(R u24 Z1130 24),(R Z5341 u96 96),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u58 Z2152 58),Z6767,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3115,(R Z7270 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z531 15),(R Z4549 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R Z5736 u96 96),Z1366,Z1366⟩,⟨(R Z2343 u111 111),Z6888,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7630,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z722,(R Z4792 u72 72),Z722,Z722⟩,⟨(R u26 Z1507 26),Z6146,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2541,(R Z7040 u82 82),Z2541,Z2541⟩,⟨Z3593,Z7763,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5061,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1957 102),Z6619,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7197 u82 82),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R Z4222 u103 103),Z300,Z300⟩,⟨(R u24 Z1189 24),(R (R Z5394 u103 103) u120 120),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2185 u122 122),Z6809,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 Z3154 127),Z7344,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z588,(R Z4682 u120 120),Z588,Z588⟩,⟨(R u26 Z1397 26),Z5852,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u112 Z2377 112),(R Z6911 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,Z7656,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4831 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6198 u82 82),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z7065,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1072,(R Z5147 u96 96),Z1072,Z1072⟩,⟨Z2084,Z6720,Z2084,Z2084⟩,⟨(R u58 Z2966 58),(R Z7229 u82 82),(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4328 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1236 26),(R Z5451 u120 120),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2235,Z6831,Z2235,Z2235⟩,⟨Z3218,Z7445,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4740 u72 72) u76 76) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1413,Z6031,Z1413,Z1413⟩,⟨(R u102 Z2394 102),Z6961,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3455,Z7692,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4886 u72 72) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6302,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),Z7108,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3746,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R Z4941 u76 76) u96 96),Z967,Z967⟩,⟨(R Z1817 u103 103),Z6474,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2738 113),Z7139,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4038 u72 72) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1096,(R (R Z5265 u96 96) u120 120),Z1096,Z1096⟩,⟨Z2140,(R Z6749 u82 82),Z2140,Z2140⟩,⟨(R u127 Z3062 127),(R Z7254 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z503,Z4508,Z503,Z503⟩,⟨(R u58 (R u26 Z1301 26) 58),(R Z5651 u120 120),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u112 Z2280 112),Z6860,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u127 Z3256 127),Z7593,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z709,(R (R Z4773 u72 72) u96 96),Z709,Z709⟩,⟨Z1494,Z6094,Z1494,Z1494⟩,⟨(R u113 Z2528 113),Z6998,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3521,Z7735,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z988 24),(R (R (R Z5009 u76 76) u96 96) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1892 u38 38),Z6559,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2788,(R Z7179 u82 82),Z2788,Z2788⟩⟩,⟨⟨(R Z270 u38 38),(R Z4116 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1171,Z5350,Z1171,Z1171⟩,⟨(R u58 Z2156 58),Z6774,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3119 u122 122),(R Z7283 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4624 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,(R Z5746 u96 96),Z1375,Z1375⟩,⟨Z2348,Z6895,Z2348,Z2348⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4797 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1513 26),Z6162,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2545 49),(R Z7044 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3615,Z7784,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1045,(R Z5077 u96 96),Z1045,Z1045⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6667,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2880 u40 40),(R Z7215 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4270 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1193 24),Z5401,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2189,Z6816,Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z7360,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R Z4700 u120 120),Z618,Z618⟩,⟨Z1401,(R Z5872 u120 120),Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R Z6915 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3394,Z7662,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4838 u72 72) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z7071,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3898 u76 76),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u24 Z1077 24),Z5196,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2110,Z6727,Z2110,Z2110⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z7234 u82 82),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4358 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1277,(R Z5459 u96 96),Z1277,Z1277⟩,⟨(R Z2240 u111 111),Z6836,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R Z3225 u122 122),Z7459,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z686,(R (R Z4746 u72 72) u76 76),Z686,Z686⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6042,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6971,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3462,Z7700,Z3462,Z3462⟩⟩,⟨⟨Z938,(R Z4897 u72 72),Z938,Z938⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6335,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2682,Z7114,Z2682,Z2682⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z973,(R Z4950 u76 76),Z973,Z973⟩,⟨(R u36 Z1826 36),Z6518,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2745 113),Z7143,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4052 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R Z5295 u120 120),Z1122,Z1122⟩,⟨(R u58 Z2144 58),(R Z6754 u82 82),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3085 58),(R Z7260 u82 82),(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4530 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1305 26),(R Z5690 u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2318,Z6871,Z2318,Z2318⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7602,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z714,(R (R Z4781 u72 72) u120 120),Z714,Z714⟩,⟨Z1499,Z6106,Z1499,Z1499⟩,⟨(R u113 Z2532 113),Z7007,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,Z7739,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R (R Z5039 u76 76) u120 120),Z1005,Z1005⟩,⟨Z1897,Z6587,Z1897,Z1897⟩,⟨(R u102 Z2798 102),(R Z7184 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z281,(R Z4148 u96 96),Z281,Z281⟩,⟨(R Z1179 u88 88),(R (R Z5365 u96 96) u103 103),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2167,Z6783,Z2167,Z2167⟩,⟨(R Z3123 u122 122),(R Z7288 u82 82),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z574,(R (R Z4640 u103 103) u120 120),Z574,Z574⟩,⟨Z1388,(R Z5817 u103 103),Z1388,Z1388⟩,⟨Z2367,(R Z6901 u82 82),Z2367,Z2367⟩,⟨Z3324,Z7646,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4802 u72 72) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u26 Z1517 26),(R Z6174 u82 82),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z7049 u82 82),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3619,Z7791,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1052,(R Z5091 u96 96),Z1052,Z1052⟩,⟨(R u102 Z1968 102),Z6695,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7219 u82 82),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u24 Z365 24),Z4290,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1197 24),(R Z5409 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2215,Z6821,Z2215,Z2215⟩,⟨(R u58 Z3182 58),Z7395,(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4728 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1405 26),Z5986,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u112 Z2386 112),Z6930,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7674,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4852 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6218 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z7097,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z3988 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1082,Z5207,Z1082,Z1082⟩,⟨Z2116,Z6732,Z2116,Z2116⟩,⟨(R u58 Z2986 58),(R Z7239 u82 82),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4440 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z5489,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2245,Z6842,Z2245,Z2245⟩,⟨(R Z3229 u122 122),Z7486,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z691,(R Z4751 u72 72),Z691,Z691⟩,⟨Z1452,Z6055,Z1452,Z1452⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6976,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3488,Z7707,Z3488,Z3488⟩⟩,⟨⟨Z943,(R Z4905 u76 76),Z943,Z943⟩,⟨(R u102 Z1755 102),Z6402,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7119,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,(R Z4924 u76 76),Z952,Z952⟩,⟨(R u36 Z1770 36),Z6430,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z7125,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R (R Z4008 u72 72) u96 96),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u24 Z1088 24),(R Z5247 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2133,Z6739,Z2133,Z2133⟩,⟨(R u127 Z3045 127),(R Z7245 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4460 u120 120),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5601 u96 96),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u36 Z2256 36),Z6848,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3247 63),Z7574,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z697,(R Z4761 u72 72),Z697,Z697⟩,⟨Z1473,Z6067,Z1473,Z1473⟩,⟨(R u49 Z2514 49),Z6982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3498,Z7723,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),(R (R Z4980 u76 76) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z1834 36),Z6538,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2768,Z7163,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4080 u76 76) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1127 u82 82),(R Z5316 u96 96),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2149,(R Z6760 u82 82),Z2149,Z2149⟩,⟨Z3106,(R Z7267 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4543 u96 96) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1343,(R Z5732 u96 96),Z1343,Z1343⟩,⟨Z2340,Z6881,Z2340,Z2340⟩,⟨(R u63 Z3271 63),Z7624,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R Z4787 u72 72),Z719,Z719⟩,⟨Z1504,Z6131,Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z7034,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3579,Z7759,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5054 u76 76) u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6614,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2826 63),(R Z7191 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z292 102),Z4184,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1186 24),(R Z5371 u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2180,Z6806,Z2180,Z2180⟩,⟨(R u127 Z3151 127),Z7338,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z585,(R Z4664 u120 120),Z585,Z585⟩,⟨Z1394,(R Z5844 u120 120),Z1394,Z1394⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z6907 u82 82),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3357,Z7652,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R Z6190 u82 82),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z7057,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3639,Z7843,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,Z5137,Z1064,Z1064⟩,⟨(R Z2001 u40 40),Z6716,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R Z7225 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1202 24),(R Z5440 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2224,Z6827,Z2224,Z2224⟩,⟨Z3201,Z7432,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4736 u72 72) u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u26 Z1410 26),Z6018,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u102 Z2391 102),Z6944,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3451,Z7683,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1659,Z6242,Z1659,Z1659⟩,⟨Z2645,Z7104,Z2645,Z2645⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R (R Z4934 u76 76) u120 120),Z964,Z964⟩,⟨(R (R Z1812 u100 100) u103 103),Z6442,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2731 113),Z7132,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4026 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1092 24),(R Z5261 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2137,Z6745,Z2137,Z2137⟩,⟨(R u127 Z3056 127),(R Z7251 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4482 u103 103),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5635 u120 120),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u112 Z2269 112),Z6853,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3252 127),Z7586,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R Z4769 u72 72),Z705,Z705⟩,⟨Z1481,Z6087,Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6990,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3506,Z7728,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R (R Z4991 u76 76) u96 96),Z985,Z985⟩,⟨Z1871,Z6554,Z1871,Z1871⟩,⟨(R Z2778 u38 38),Z7170,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z249,(R Z4100 u76 76),Z249,Z249⟩,⟨Z1155,Z5345,Z1155,Z1155⟩,⟨(R u58 Z2153 58),Z6768,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3116,(R Z7279 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z550 79),(R Z4551 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1369,(R Z5737 u96 96),Z1369,Z1369⟩,⟨(R Z2344 u111 111),Z6889,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7633,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z723,(R Z4793 u72 72),Z723,Z723⟩,⟨Z1510,Z6150,Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z7041 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,Z7766,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5062 u96 96),Z1023,Z1023⟩,⟨(R u102 Z1960 102),Z6622,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u24 Z2866 24),(R Z7198 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z309 15),Z4230,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z5397,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2186 u122 122),Z6813,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u127 Z3162 127),Z7350,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z589,(R Z4684 u120 120),Z589,Z589⟩,⟨(R u26 Z1398 26),Z5856,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u112 Z2378 112),(R Z6912 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3378,Z7657,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4835 u72 72) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6199 u82 82),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z7066,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3649⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨Z1074,(R Z5175 u120 120),Z1074,Z1074⟩,⟨Z2104,Z6721,Z2104,Z2104⟩,⟨(R u58 Z2968 58),(R Z7230 u82 82),(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨(R u65 Z437 65),Z4342,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1261,(R (R Z5456 u96 96) u103 103),Z1261,Z1261⟩,⟨(R Z2236 u111 111),Z6833,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3219,Z7450,Z3219,Z3219⟩⟩,⟨⟨Z669,(R (R (R Z4743 u72 72) u76 76) u103 103),Z669,Z669⟩,⟨Z1414,(R Z6034 u82 82),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6966,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,Z7693,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6310,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u36 Z2666 36),Z7110,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3747,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z4945 u76 76),Z969,Z969⟩,⟨(R u36 Z1820 36),Z6482,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2739 113),Z7140,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4040 u72 72) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1110,(R Z5266 u96 96),Z1110,Z1110⟩,⟨Z2141,(R Z6751 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3063 127),(R Z7255 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4512,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1302 26),(R (R Z5660 u96 96) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6861,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u127 Z3257 127),Z7594,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z710,(R Z4777 u72 72),Z710,Z710⟩,⟨Z1495,Z6095,Z1495,Z1495⟩,⟨(R u113 Z2529 113),Z6999,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3524,Z7736,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3817,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z989 24),(R (R Z5010 u76 76) u96 96),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1893 u38 38),Z6562,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7180 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4120 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1174,(R Z5352 u96 96),Z1174,Z1174⟩,⟨Z2163,Z6776,Z2163,Z2163⟩,⟨(R Z3120 u122 122),(R Z7284 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4628 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,(R (R Z5750 u96 96) u120 120),Z1376,Z1376⟩,⟨Z2354,Z6897,Z2354,Z2354⟩,⟨Z3320,Z7640,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R Z4798 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1514,Z6163,Z1514,Z1514⟩,⟨(R u58 (R u49 Z2546 49) 58),(R Z7045 u82 82),(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3616,Z7787,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1046,Z5081,Z1046,Z1046⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6675,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2912,(R Z7216 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4272 u96 96),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1194 24),Z5402,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2191,Z6818,Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z7366,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4704,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1402,(R Z5962 u82 82),Z1402,Z1402⟩,⟨(R u102 Z2383 102),Z6920,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3395,Z7663,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4846 u72 72) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6211 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z7080,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3976 u72 72) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u24 Z1078 24),(R Z5197 u96 96),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2112,Z6728,Z2112,Z2112⟩,⟨(R u58 Z2979 58),(R Z7235 u82 82),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1280,(R (R Z5461 u96 96) u120 120),Z1280,Z1280⟩,⟨(R Z2241 u111 111),Z6837,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3226 u122 122),Z7462,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z688,(R (R (R Z4748 u72 72) u76 76) u120 120),Z688,Z688⟩,⟨(R (R Z1444 u76 76) u90 90),Z6043,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u112 Z2493 112),Z6972,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3463,Z7701,Z3463,Z3463⟩⟩,⟨⟨Z939,(R (R Z4901 u72 72) u120 120),Z939,Z939⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6338,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2688,Z7115,Z2688,Z2688⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,(R Z4953 u76 76),Z974,Z974⟩,⟨(R u36 Z1827 36),Z6519,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2750,Z7149,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),(R Z4062 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5300 u120 120),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2145,(R Z6755 u82 82),Z2145,Z2145⟩,⟨(R u58 Z3086 58),(R Z7261 u82 82),(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4532 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z5706 u120 120),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2319,Z6875,Z2319,Z2319⟩,⟨(R u63 Z3265 63),Z7608,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R Z4782 u72 72),Z715,Z715⟩,⟨Z1500,Z6110,Z1500,Z1500⟩,⟨(R u113 Z2533 113),Z7023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,Z7743,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R Z5040 u76 76),Z1006,Z1006⟩,⟨(R u102 Z1906 102),Z6590,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2799 102),(R Z7185 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4158 u103 103),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1180 u88 88),(R Z5366 u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2169,Z6784,Z2169,Z2169⟩,⟨Z3124,(R Z7290 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z579,(R Z4644 u103 103),Z579,Z579⟩,⟨Z1389,(R (R Z5836 u103 103) u120 120),Z1389,Z1389⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6902 u82 82),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3325,Z7647,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R Z4806 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u26 Z1518 26),(R Z6182 u82 82),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z7050 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3620,Z7792,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1053,(R Z5099 u120 120),Z1053,Z1053⟩,⟨(R u102 Z1969 102),Z6702,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2932 49),(R Z7221 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4301 u120 120),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u24 Z1198 24),(R Z5415 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2217,Z6823,Z2217,Z2217⟩,⟨(R u58 Z3194 58),Z7411,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4732,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1406 26),Z5991,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u112 Z2387 112),Z6934,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,Z7676,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4853 u72 72) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z7098,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z3998 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1083,(R Z5211 u96 96),Z1083,Z1083⟩,⟨Z2121,Z6735,Z2121,Z2121⟩,⟨Z3018,(R Z7240 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z455,Z4442,Z455,Z455⟩,⟨(R Z1286 u90 90),(R Z5491 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2246,Z6843,Z2246,Z2246⟩,⟨(R u63 Z3232 63),Z7567,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z692,(R Z4752 u72 72),Z692,Z692⟩,⟨Z1468,Z6058,Z1468,Z1468⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6977,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3489,Z7708,Z3489,Z3489⟩⟩,⟨⟨Z948,(R (R Z4910 u76 76) u96 96),Z948,Z948⟩,⟨(R u102 Z1756 102),Z6410,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z7120,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z960,(R Z4925 u76 76),Z960,Z960⟩,⟨(R u36 Z1771 36),Z6434,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),Z7126,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,(R (R Z4018 u72 72) u103 103),Z194,Z194⟩,⟨(R u24 Z1089 24),Z5251,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2134,Z6742,Z2134,Z2134⟩,⟨(R u127 Z3049 127),(R Z7246 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,Z4464,Z472,Z472⟩,⟨(R u26 Z1293 26),(R (R Z5605 u96 96) u120 120),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u36 Z2257 36),Z6850,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3248 127),Z7575,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R (R Z4765 u72 72) u120 120),Z702,Z702⟩,⟨Z1478,Z6071,Z1478,Z1478⟩,⟨(R u49 Z2518 49),Z6983,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3500,Z7724,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z982 24),(R Z4984 u76 76),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u36 Z1838 36),Z6539,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2775,Z7164,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4092 u76 76) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5324 u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u58 Z2150 58),(R Z6761 u82 82),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨Z3107,(R Z7268 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4544 u96 96) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1362,(R Z5733 u96 96),Z1362,Z1362⟩,⟨Z2341,(R Z6884 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3273 63),Z7625,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z720,(R (R Z4788 u72 72) u96 96),Z720,Z720⟩,⟨(R u26 Z1505 26),Z6138,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2538 113),(R Z7037 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,Z7760,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1020 u82 82),(R (R Z5055 u76 76) u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6615,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2847 127),(R Z7192 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4188,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1187 24),(R Z5372 u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2183 u122 122),Z6807,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u127 Z3152 127),Z7339,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z586,Z4668,Z586,Z586⟩,⟨(R u26 Z1395 26),(R Z5850 u120 120),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u112 Z2375 112),(R Z6908 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,Z7654,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1546,(R Z6194 u82 82),Z1546,Z1546⟩,⟨(R (R Z2593 u82 82) u122 122),Z7058,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1070,(R Z5141 u96 96),Z1070,Z1070⟩,⟨(R Z2002 u40 40),Z6718,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),(R Z7227 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4322,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u24 Z1204 24),Z5441,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2225,Z6829,Z2225,Z2225⟩,⟨Z3212,Z7442,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4738 u72 72) u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1411,Z6023,Z1411,Z1411⟩,⟨(R u102 Z2392 102),Z6959,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3452,Z7685,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4882 u72 72) u103 103),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6263,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z7105,Z2647,Z2647⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3742,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z965,(R Z4935 u76 76),Z965,Z965⟩,⟨(R (R Z1813 u100 100) u103 103),Z6455,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2732 113),Z7133,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4028 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1094,(R Z5262 u96 96),Z1094,Z1094⟩,⟨Z2138,Z6746,Z2138,Z2138⟩,⟨(R u127 Z3057 127),(R Z7252 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,Z4488,Z481,Z481⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5640 u120 120),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2271,Z6854,Z2271,Z2271⟩,⟨(R u127 Z3253 127),Z7588,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,(R Z4771 u72 72),Z707,Z707⟩,⟨Z1482,Z6090,Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6992,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3517,Z7730,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z35,Z35⟩,⟨Z986,(R Z5001 u76 76),Z986,Z986⟩,⟨Z1885,Z6555,Z1885,Z1885⟩,⟨(R Z2779 u38 38),(R Z7176 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z259,(R Z4104 u76 76),Z259,Z259⟩,⟨Z1167,Z5346,Z1167,Z1167⟩,⟨Z2154,Z6770,Z2154,Z2154⟩,⟨Z3117,(R Z7280 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u79 Z551 79),(R Z4552 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1370,(R (R Z5740 u96 96) u120 120),Z1370,Z1370⟩,⟨(R Z2345 u111 111),Z6890,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3317,Z7634,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4794 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u26 Z1511 26),Z6155,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z7042 u82 82),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3613,Z7773,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z5070 u120 120),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6623,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u24 Z2872 24),(R Z7199 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4254,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1191 24),Z5398,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2187 u122 122),Z6814,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3163 127),Z7351,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z590,Z4688,Z590,Z590⟩,⟨Z1399,Z5862,Z1399,Z1399⟩,⟨Z2380,(R Z6913 u82 82),Z2380,Z2380⟩,⟨Z3380,Z7658,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R Z4836 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1550 u96 96),(R Z6202 u82 82),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2608 49),Z7069,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨Z1075,Z5177,Z1075,Z1075⟩,⟨Z2107,Z6722,Z2107,Z2107⟩,⟨(R u58 Z2971 58),(R Z7232 u82 82),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u65 Z440 65),Z4344,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1273,(R Z5457 u96 96),Z1273,Z1273⟩,⟨(R Z2237 u111 111),Z6834,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3223,Z7451,Z3223,Z3223⟩⟩,⟨⟨Z671,(R (R Z4744 u72 72) u76 76),Z671,Z671⟩,⟨Z1429,(R Z6035 u82 82),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6968,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3458,Z7694,Z3458,Z3458⟩⟩,⟨⟨Z887,(R Z4888 u72 72),Z887,Z887⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6311,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2667 36),Z7112,(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R Z4946 u76 76),Z970,Z970⟩,⟨(R u36 Z1821 36),Z6495,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2743 113),Z7141,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R Z5267 u96 96),Z1111,Z1111⟩,⟨(R u58 Z2142 58),(R Z6752 u82 82),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3071,(R Z7257 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4524 u96 96) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5662 u96 96),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2295,Z6869,Z2295,Z2295⟩,⟨(R u127 Z3259 127),Z7595,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R Z4778 u72 72),Z711,Z711⟩,⟨Z1496,(R Z6102 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2530 113),Z7004,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3525,Z7737,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z5011 u76 76) u96 96),Z990,Z990⟩,⟨(R Z1894 u38 38),Z6563,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2796 102),(R Z7182 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z272 u38 38),Z4130,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5360 u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2164,Z6777,Z2164,Z2164⟩,⟨(R Z3121 u122 122),(R Z7285 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4630 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1381,(R (R Z5751 u96 96) u120 120),Z1381,Z1381⟩,⟨Z2355,Z6898,Z2355,Z2355⟩,⟨Z3321,Z7643,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z732 15),(R Z4800 u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1515,(R Z6170 u82 82),Z1515,Z1515⟩,⟨(R u49 Z2547 49),(R Z7047 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3617,Z7788,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1048,(R Z5085 u120 120),Z1048,Z1048⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6683,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u58 (R u49 Z2917 49) 58),(R Z7217 u82 82),(R u58 (R u49 Z2917 49) 58),(R u58 (R u49 Z2917 49) 58)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4282 u103 103),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u24 Z1195 24),(R Z5405 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2212,Z6819,Z2212,Z2212⟩,⟨Z3175,Z7368,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4708,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1403,(R Z5963 u82 82),Z1403,Z1403⟩,⟨Z2384,Z6921,Z2384,Z2384⟩,⟨Z3412,Z7665,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R Z4848 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6214 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z7095,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3658⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3980 u72 72),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u24 Z1079 24),(R Z5205 u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2113,Z6729,Z2113,Z2113⟩,⟨(R u58 (R u26 Z2981 26) 58),(R Z7236 u82 82),(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4366,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),(R Z5462 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2242,Z6839,Z2242,Z2242⟩,⟨Z3227,Z7480,Z3227,Z3227⟩⟩,⟨⟨Z689,(R (R Z4749 u72 72) u76 76),Z689,Z689⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6050,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6973,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3465,Z7702,Z3465,Z3465⟩⟩,⟨⟨Z940,(R (R Z4902 u72 72) u120 120),Z940,Z940⟩,⟨Z1712,Z6342,Z1712,Z1712⟩,⟨(R (R Z2694 u100 100) u120 120),Z7116,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z975 24),(R (R Z4955 u76 76) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u36 Z1828 36),Z6527,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2753,Z7158,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),(R Z4064 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5304 u120 120),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u58 Z2146 58),(R Z6756 u82 82),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3087 58),(R Z7262 u82 82),(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4536 u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R (R Z5725 u96 96) u103 103),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2326,Z6876,Z2326,Z2326⟩,⟨(R u63 Z3266 63),Z7609,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z716,(R Z4783 u72 72),Z716,Z716⟩,⟨(R u26 Z1501 26),Z6118,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2534 113),Z7028,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z7754,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,(R Z5041 u76 76),Z1016,Z1016⟩,⟨(R Z1923 u103 103),Z6595,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R Z2801 u120 120),(R Z7186 u82 82),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4160 u103 103),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1181,(R Z5367 u96 96),Z1181,Z1181⟩,⟨Z2171,Z6785,Z2171,Z2171⟩,⟨(R u63 Z3127 63),Z7320,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z580,(R Z4648 u103 103),Z580,Z580⟩,⟨Z1390,(R Z5840 u120 120),Z1390,Z1390⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6904 u82 82),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3326,Z7648,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),(R Z4807 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u26 Z1519 26),(R Z6185 u82 82),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2551 49),(R Z7051 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,Z7794,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1057,Z5101,Z1057,Z1057⟩,⟨(R u102 Z1970 102),Z6703,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2952 113),(R Z7222 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4302 u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u24 Z1199 24),(R Z5416 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2218,Z6824,Z2218,Z2218⟩,⟨(R u58 Z3195 58),Z7424,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4733 u72 72) u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1407 26),Z5994,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6935,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3436,Z7678,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6222 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z7099,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4000 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1085,(R Z5219 u120 120),Z1085,Z1085⟩,⟨Z2125,Z6736,Z2125,Z2125⟩,⟨(R u63 Z3024 63),(R Z7242 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,Z4444,Z459,Z459⟩,⟨Z1287,(R Z5496 u120 120),Z1287,Z1287⟩,⟨(R u36 Z2250 36),Z6844,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3233 63),Z7568,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R Z4753 u72 72),Z694,Z694⟩,⟨Z1469,Z6059,Z1469,Z1469⟩,⟨(R u49 Z2510 49),Z6978,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3491,Z7709,Z3491,Z3491⟩⟩,⟨⟨Z949,(R (R Z4918 u76 76) u120 120),Z949,Z949⟩,⟨(R u102 Z1757 102),Z6411,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2699 u100 100) u120 120),Z7122,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32064 ok32064)
