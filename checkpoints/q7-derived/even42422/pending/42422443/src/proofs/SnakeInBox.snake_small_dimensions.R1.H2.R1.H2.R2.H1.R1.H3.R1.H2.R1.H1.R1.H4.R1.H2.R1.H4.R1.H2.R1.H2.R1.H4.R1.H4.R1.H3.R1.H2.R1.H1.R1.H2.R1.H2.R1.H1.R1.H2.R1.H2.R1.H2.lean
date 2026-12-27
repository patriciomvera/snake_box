import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s27288 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061240366) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 14362001436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995510293) (lf 12819185706) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623416) (lf 120960238452816) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 79791760605864921497911300) (lf 1008885487810838544) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 8855256906177794457646) (lf 7583703081) (lf 7583703081)) (node (lf 1826911) (lf 828737101985349640) (lf 1826911) (lf 1826911)) (lf 3457287)) (node (node (lf 79724190736521) (lf 9150512881256066826256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564855) (lf 9150566945342316298294) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 114359142055956) (lf 16040911047) (lf 16040911047)) (lf 3440961)) (node (node (lf 6107389979) (lf 123151745351704) (lf 6107389979) (lf 6107389979)) (node (lf 100949364644900102929465414) (lf 136354072559706) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 111225898279995991998988336) (lf 945857082320945200) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3187075))) (node (node (node (lf 1335435) (lf 107214598111286) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 783718698971414568) (lf 31338833174565) (lf 31338833174565)) (node (lf 1098999269653250196) (lf 12348809272) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 70926889558125)) (node (node (lf 9597722763) (lf 8855193839290336739344) (lf 9597722763) (lf 9597722763)) (node (lf 2007219) (lf 117659421818926) (lf 2007219) (lf 2007219)) (node (lf 1153045214564942032) (lf 8707754990291166740488) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424537)) (node (node (lf 5570207763) (lf 4832067608) (lf 5570207763) (lf 5570207763)) (node (lf 1728707) (lf 1080987063388209210) (lf 1728707) (lf 1728707)) (node (lf 136355549839528) (lf 882803388063301668) (lf 136355549839528) (lf 136355549839528)) (lf 3260747)) (node (node (lf 221207) (lf 113258019799064) (lf 221207) (lf 221207)) (node (lf 1712209) (lf 981897976786665550) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 14764703792) (lf 16577896691) (lf 16577896691)) (lf 107212047581200))) (node (node (node (lf 9463472261) (lf 136352529055816) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1080956277062320168) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 16375513183) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105591)) (node (node (lf 1206980094371930116) (lf 7822239221555506102288) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 135802102669491) (lf 1008901982364893230) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876131) (lf 6789149493632830849036) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 46731190509587) (lf 92367298560024) (lf 46731190509587) (lf 46731190509587)) (node (lf 56630687883271) (lf 113258019799112) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 15838576676) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 1564823) (lf 92363808899100) (lf 1564823) (lf 1564823)) (node (lf 123159329751184) (lf 1564767) (lf 123159329751184) (lf 123159329751184)) (node (lf 13724918087124272316500) (lf 7674737348549831868472) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 10938974232))) (node (node (node (lf 11208302727) (lf 1008922871206674499) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 11275305000) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810525) (lf 891787497707962376) (lf 1810525) (lf 1810525)) (lf 8658034801)) (node (node (lf 13892706443) (lf 981863889644355600) (lf 13892706443) (lf 13892706443)) (node (lf 3825541145) (lf 100063880216630) (lf 3825541145) (lf 3825541145)) (node (lf 7852564517) (lf 114358605185036) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 14429642899) (lf 1080963973643681816) (lf 14429642899) (lf 14429642899)) (node (lf 12175256455500754599946) (lf 131955220676686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194347) (lf 120957419880486) (lf 16175194347) (lf 16175194347)) (lf 3285391)) (node (node (lf 303139) (lf 1008906378532012060) (lf 303139) (lf 303139)) (node (lf 120410819158163) (lf 105013292859412) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986798647) (lf 115461874925636) (lf 7986798647) (lf 7986798647)) (lf 10939334684)))) (node (node (node (node (lf 155659) (lf 13087653934) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 16643981340) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206611) (lf 107764957872176) (lf 134705007206611) (lf 134705007206611)) (node (lf 17249018101) (lf 129756465823826) (lf 17249018101) (lf 17249018101))) (node (node (lf 756683911430455428) (lf 756683904920027152) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1466419) (lf 954858784151781422) (lf 1466419) (lf 1466419)) (node (lf 778319) (lf 1098953083654111240) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 114908697043081) (lf 8855401004873196158992) (lf 114908697043081) (lf 114908697043081)) (node (lf 175930450837552) (lf 9150666024534118629430) (lf 175930450837552) (lf 175930450837552)) (node (lf 15503777959) (lf 134150351650836) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 15944730714125) (lf 13825064984) (lf 15944730714125) (lf 15944730714125)) (node (lf 131405666967755) (lf 15033401440) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107217) (lf 1098979471933243440) (lf 132507192107217) (lf 132507192107217)) (lf 3416479))) (node (node (node (lf 7158066364012550996100) (lf 954870335600754742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 819747495050919976) (lf 31338833174537) (lf 31338833174537)) (node (lf 12618104422856248672278) (lf 13289119814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14020102025499227553884)) (node (node (lf 11476787339) (lf 783705504831881232) (lf 11476787339) (lf 11476787339)) (node (lf 16443187349) (lf 136351119769646) (lf 16443187349) (lf 16443187349)) (node (lf 1153045214564843680) (lf 115457848393736) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440925)) (node (node (lf 10134659219) (lf 123151744991256) (lf 10134659219) (lf 10134659219)) (node (lf 11953940565910645915652) (lf 13825065032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 936849882931986468) (lf 7315742763) (lf 7315742763)) (lf 3440975)) (node (node (lf 778263) (lf 116556554731544) (lf 778263) (lf 778263)) (node (lf 62128917192783) (lf 1008922873085821012) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 8707691962986127622194) (lf 16577880275) (lf 16577880275)) (lf 107212047859728))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (node (lf 11745452171) (lf 954855485617012776) (lf 11745452171) (lf 11745452171)) (node (lf 121510733439131) (lf 76974940848136) (lf 121510733439131) (lf 121510733439131)) (lf 2056431)) (node (node (lf 1171471) (lf 8855256889685120040976) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 100060390441014) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892515) (lf 882782497342357516) (lf 1892515) (lf 1892515)) (lf 3227943)) (node (node (lf 10182981046450943836164) (lf 11677319192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1035945575865442498) (lf 1008923970718318664) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441600868458) (lf 882796790993518630) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440993)) (node (node (lf 2214830105) (lf 1080956277062172700) (lf 2214830105) (lf 2214830105)) (node (lf 1728595) (lf 105012487651336) (lf 1728595) (lf 1728595)) (node (lf 16443662549) (lf 8707773031077955321912) (lf 16443662549) (lf 16443662549)) (lf 107214061027352))) (node (node (node (lf 11208417415) (lf 1008926174237950042) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 8855392010868080934952) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398294557) (lf 990866690986508296) (lf 51133398294557) (lf 51133398294557)) (lf 1056881)) (node (node (lf 7600842263877932630150) (lf 79173159288848) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639145) (lf 119858981978166) (lf 12416639145) (lf 12416639145)) (node (lf 1876165) (lf 882786895388770324) (lf 1876165) (lf 1876165)) (lf 3424567)) (node (node (lf 963870385950048390) (lf 475160) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 129207314800843) (lf 119860995244116) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 101166478721066) (lf 16040943823) (lf 16040943823)) (lf 3506545)) (node (node (lf 1368227) (lf 131948912001052) (lf 1368227) (lf 1368227)) (node (lf 8043744303020015894674) (lf 9932890132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 9003074065242245660740) (lf 16712130775) (lf 16712130775)) (lf 123158389325852)))) (node (node (node (node (lf 1204357) (lf 1080959575597277230) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 1080977167783411740) (lf 127005875364007) (lf 127005875364007)) (node (lf 134705007206597) (lf 1564720) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284664) (lf 134156257230956) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 92368641532038) (lf 1008885487810871312) (lf 92368641532038) (lf 92368641532038)) (node (lf 12282388627) (lf 1116988373153038382) (lf 12282388627) (lf 12282388627)) (node (lf 1827023) (lf 7453313342881852227592) (lf 1827023) (lf 1827023)) (lf 3457297)) (node (node (lf 7674566190327676371080) (lf 1008885489690476560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1597507) (lf 136347495497786) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 97859890708516) (lf 16712081637) (lf 16712081637)) (lf 3260741)) (node (node (lf 10478164982626875818004) (lf 15033171992) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 113813078204559) (lf 7896161339924160348238) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419347153) (lf 1098986069003108400) (lf 141303419347153) (lf 141303419347153)) (lf 3359103))) (node (node (node (lf 2483101701) (lf 475171) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 7822239234749645635624) (lf 31339370061833) (lf 31339370061833)) (node (lf 135804116066455) (lf 14094426194) (lf 135804116066455) (lf 135804116066455)) (lf 1007735)) (node (node (lf 13624500363) (lf 7895990169053459496976) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 927837189072076846) (lf 31339772796967) (lf 31339772796967)) (node (lf 876647) (lf 9003074032256896827400) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 12013723795) (lf 92362869375000) (lf 12013723795) (lf 12013723795)) (node (lf 1026937276495052932) (lf 15033172040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726091) (lf 13153894436) (lf 15906726091) (lf 15906726091)) (lf 3227987)) (node (node (lf 1319063) (lf 1080983764853276696) (lf 1319063) (lf 1319063)) (node (lf 53331750363153) (lf 8855446079352376918102) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 108863597101106) (lf 16309182643) (lf 16309182643)) (lf 927848735286345744))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (node (lf 1400973) (lf 92367298822184) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 7305577260705321746440) (lf 138003407855819) (lf 138003407855819)) (lf 1958111)) (node (node (lf 3154239495) (lf 927820693310488592) (lf 3154239495) (lf 3154239495)) (node (lf 9076653869361651826838) (lf 1116992771199549494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990851) (lf 7305739392490930634764) (lf 1990851) (lf 1990851)) (lf 3309867)) (node (node (lf 1237015) (lf 1116988373152940056) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 123153624596552) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 7231952430489609371686) (lf 16175177957) (lf 16175177957)) (lf 3539297)) (node (node (lf 2214797329) (lf 927837185984806940) (lf 2214797329) (lf 2214797329)) (node (lf 102158438020456222141603906) (lf 12818907144) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547861) (lf 8707809059874974351416) (lf 16443547861) (lf 16443547861)) (lf 548888))) (node (node (node (lf 1122313) (lf 783705503086870544) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 8855446054063609479208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057693) (lf 7231871349203642138632) (lf 68725987057693) (lf 68725987057693)) (lf 17248952545)) (node (node (lf 26939175837705) (lf 119856431841296) (lf 26939175837705) (lf 26939175837705)) (node (lf 136351858475176) (lf 12214829110) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 882786895388868628) (lf 1892455) (lf 1892455)) (lf 3391803)) (node (node (lf 10330320810210796666888) (lf 131948912001048) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 981897982089117834) (lf 14228095060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 134151828045866) (lf 16040714415) (lf 16040714415)) (lf 3309941)) (node (node (lf 1315106069458231330) (lf 116553870278684) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1744981) (lf 107758515421220) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 120959567364166) (lf 16577781975) (lf 16577781975)) (lf 107213658587176)))) (node (node (node (node (lf 1204359) (lf 1116988373153112110) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1117015860944044060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 990909030104334484) (lf 12819251250) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846315739)) (node (node (lf 2885787659) (lf 756683907067609104) (lf 2885787659) (lf 2885787659)) (node (lf 1089971177395601554) (lf 1080959575597318190) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 106390194929471084095471648) (lf 9002839845076273135624) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3277077)) (node (node (lf 936836693155217544) (lf 92361661317144) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 680003) (lf 1015866) (lf 680003) (lf 680003)) (node (lf 136355549855972) (lf 393252) (lf 136355549855972) (lf 136355549855972)) (lf 3424585)) (node (node (lf 270363) (lf 963883575726948376) (lf 270363) (lf 270363)) (node (lf 8191291231262545068174) (lf 963883578277150798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 14093533232) (lf 7852679251) (lf 7852679251)) (lf 3506559))) (node (node (node (lf 4630618117) (lf 1597512) (lf 4630618117) (lf 4630618117)) (node (lf 12416524455) (lf 819747499480105000) (lf 12416524455) (lf 12416524455)) (node (lf 1108007568553853078) (lf 14967079004) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974943)) (node (node (lf 15944059559941) (lf 783705508321542160) (lf 15944059559941) (lf 15944059559941)) (node (lf 11437512781245968695318) (lf 9150548926545760272430) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892581) (lf 76969035464716) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 14161436819) (lf 954855485616750616) (lf 14161436819) (lf 14161436819)) (node (lf 43435608825863) (lf 954876376337989704) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250187) (lf 13556596772) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 1269903) (lf 123153624596504) (lf 1269903) (lf 1269903)) (node (lf 123709085573265) (lf 9150666047623862812768) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727329415253) (lf 7674728341350577111096) (lf 68727329415253) (lf 68727329415253)) (lf 1080971122617221136))) (node (node (node (lf 4765048839) (lf 963883583041880142) (lf 4765048839) (lf 4765048839)) (node (lf 15839084684) (lf 119858042454056) (lf 15839084684) (lf 15839084684)) (node (lf 8191345281055680184474) (lf 765686706262540296) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067577)) (node (node (lf 9731956871) (lf 1116971880478621712) (lf 9731956871) (lf 9731956871)) (node (lf 3825655833) (lf 963870381587365942) (lf 3825655833) (lf 3825655833)) (node (lf 7852630117) (lf 9002839847275296391180) (lf 7852630117) (lf 7852630117)) (lf 3178801)) (node (node (lf 3691175943) (lf 12214255640) (lf 3691175943) (lf 3691175943)) (node (lf 1477220814650114056) (lf 116562057658446) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211023) (lf 107763280150566) (lf 7584211023) (lf 7584211023)) (lf 3178861)) (node (node (lf 6509830161) (lf 95665833492508) (lf 6509830161) (lf 6509830161)) (node (lf 120410953392339) (lf 882810539720867852) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 108864805060676) (lf 8121147479) (lf 8121147479)) (lf 123156241842200))) (node (node (node (lf 40133852274697) (lf 9663873040) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719377) (lf 819750794525327406) (lf 3288719377) (lf 3288719377)) (node (lf 123160135155924) (lf 93467615510536) (lf 123160135155924) (lf 123160135155924)) (lf 3285391)) (node (node (lf 82209907429028706310520840) (lf 9664692240) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1414197357163462698) (lf 8265096208204882935862) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1958119) (lf 101165002326036) (lf 1958119) (lf 1958119)) (lf 3522875)) (node (node (lf 1269787) (lf 113254932742168) (lf 1269787) (lf 1269787)) (node (lf 44535523139655) (lf 136353804124246) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722499121) (lf 882806686598234160) (lf 62129722499121) (lf 62129722499121)) (lf 3424633)) (node (node (lf 30239724216359) (lf 136347495497756) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135158341) (lf 778276) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 115462277578826) (lf 2039929) (lf 2039929)) (lf 13087604776))))) (node (node (node (node (node (lf 90117) (lf 11677319203) (lf 90117) (lf 90117)) (node (lf 88859811120682653817520134) (lf 14630469660) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327672045589) (lf 11409285162) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756607032) (lf 129756331606096) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 79791760605869319544422404) (lf 1080943082922508304) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62125695639569) (lf 9150404811357684154414) (lf 62125695639569) (lf 62125695639569)) (node (lf 794719) (lf 882780298319101960) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 114908697059469) (lf 927820696397660176) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564847) (lf 8855446061760190873654) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 115458653700116) (lf 16040911015) (lf 16040911015)) (lf 3473729)) (node (node (lf 14698111123) (lf 131948912115736) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929465358) (lf 14630748250) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 12348489776) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3219847))) (node (node (node (lf 1597579) (lf 12214255651) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 95668786282536) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 14966784056) (lf 1761367) (lf 1761367)) (lf 68727329366109)) (node (node (lf 10403029131) (lf 756683910557270032) (lf 10403029131) (lf 10403029131)) (node (lf 16443138197) (lf 119858445107246) (lf 16443138197) (lf 16443138197)) (node (lf 1013431976714698912) (lf 111059801817096) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490073)) (node (node (lf 3422740499) (lf 229400) (lf 3422740499) (lf 3422740499)) (node (lf 1613893) (lf 1117024657037197370) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 11945787428) (lf 1925227) (lf 1925227)) (lf 3293515)) (node (node (lf 221199) (lf 1008922871206674456) (lf 221199) (lf 221199)) (node (lf 53331750412361) (lf 9150593980134220103758) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846332147) (lf 15838576688) (lf 16846332147) (lf 16846332147)) (lf 783715955024183312))) (node (node (node (lf 10000343173) (lf 14228414548) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488267) (lf 92367298707496) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357895706) (lf 5460866824533992112136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105583)) (node (node (lf 9731940491) (lf 7896026197850478526480) (lf 9731940491) (lf 9731940491)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925351) (lf 91268860657676) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 15944596496389) (lf 819750793317302296) (lf 15944596496389) (lf 15944596496389)) (node (lf 98531217785703672605851654) (lf 1008922871206674504) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 16375513124) (lf 68727060930667) (lf 68727060930667)) (lf 3318163)) (node (node (lf 1564815) (lf 11274616860) (lf 1564815) (lf 1564815)) (node (lf 131955422773392) (lf 860268901815189512) (lf 131955422773392) (lf 131955422773392)) (node (lf 13724936101522781798484) (lf 108863999754296) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 92369915805720))) (node (node (node (lf 13355786375) (lf 1008922877850550356) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 8265069178910537269288) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332555817045) (lf 909801896485879816) (lf 53332555817045) (lf 53332555817045)) (lf 8658034785)) (node (node (lf 11745222791) (lf 1008885487811231760) (lf 11745222791) (lf 11745222791)) (node (lf 8120639529) (lf 113261912113206) (lf 8120639529) (lf 8120639529)) (node (lf 6778560549) (lf 120955675049996) (lf 6778560549) (lf 6778560549)) (lf 3195187)) (node (node (lf 12282159239) (lf 1116992771199516696) (lf 12282159239) (lf 12282159239)) (node (lf 12175328513094792527882) (lf 136353267253326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 129753513033766) (lf 16175194343) (lf 16175194343)) (lf 3375473)) (node (node (lf 319523) (lf 1080963973643681820) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 105013292957716) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 120959433146436) (lf 7986667575) (lf 7986667575)) (lf 1335324)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848737299611694) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1015836) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510330785941) (lf 108864469516336) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303956283577) (lf 134154512400466) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 79174032212100) (lf 819734300642738192) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284424723) (lf 963865983540740142) (lf 32439284424723) (lf 32439284424723)) (node (lf 1843423) (lf 97865662087176) (lf 1843423) (lf 1843423)) (lf 3260685)) (node (node (lf 114909770817677) (lf 9150548910053085855760) (lf 114909770817677) (lf 114909770817677)) (node (lf 175930450837536) (lf 1080963974449463350) (lf 175930450837536) (lf 175930450837536)) (node (lf 16712081639) (lf 882796790993436708) (lf 16712081639) (lf 16712081639)) (lf 3178821)) (node (node (lf 18143888187405) (lf 14227767320) (lf 18143888187405) (lf 18143888187405)) (node (lf 114912858300559) (lf 136355548954736) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194321) (lf 945863679390810160) (lf 16175194321) (lf 16175194321)) (lf 3441021))) (node (node (node (lf 1089541) (lf 1008906383028650038) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 819747495990444072) (lf 31339370061861) (lf 31339370061861)) (node (lf 12618104422856248573974) (lf 13288333382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1056887)) (node (node (lf 13624270987) (lf 95667175669776) (lf 13624270987) (lf 13624270987)) (node (lf 2007189) (lf 11677958190) (lf 2007189) (lf 2007189)) (node (lf 843877) (lf 120955406614536) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 10403094675) (lf 131948911755288) (lf 10403094675) (lf 10403094675)) (node (lf 125358554259650) (lf 14227767368) (lf 125358554259650) (lf 125358554259650)) (node (lf 7181262891) (lf 12348489764) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 778255) (lf 1008923970718318616) (lf 778255) (lf 778255)) (node (lf 53331750412305) (lf 1080980467123880020) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 7453367409167124955186) (lf 16577880243) (lf 16577880243)) (lf 107212047974416))) (node (node (node (lf 13221666949) (lf 14631067738) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 1008898681950765096) (lf 15772016811) (lf 15772016811)) (node (lf 138003542139083) (lf 666607514057605128) (lf 138003542139083) (lf 138003542139083)) (lf 2056383)) (node (node (lf 1140973575) (lf 9150404794865009737744) (lf 1140973575) (lf 1140973575)) (node (lf 7010591510958326464662) (lf 12214288438) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990891) (lf 9395634188) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 14295408787) (lf 927837185984806936) (lf 14295408787) (lf 14295408787)) (node (lf 963883583311200390) (lf 117656066375752) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441399517284) (lf 936839987327270950) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473761)) (node (node (lf 2214830097) (lf 92367298560028) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 860285394489851912) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641205973) (lf 114361557975096) (lf 136905641205973) (lf 136905641205973)) (lf 100066497314840))) (node (node (node (lf 13355901063) (lf 1080987066810892384) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 9150539916047970631720) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718605853) (lf 1062924286098178056) (lf 68725718605853) (lf 68725718605853)) (lf 1056865)) (node (node (lf 1187857) (lf 113259361976336) (lf 1187857) (lf 1187857)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 16443613413) (lf 9932406804) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 31337759301653) (lf 113254932627480) (lf 31337759301653) (lf 31337759301653)) (node (lf 120410416439435) (lf 123159530176596) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 107763548586026) (lf 16040943791) (lf 16040943791)) (lf 3539313)) (node (node (lf 1400995) (lf 136347495383068) (lf 1400995) (lf 1400995)) (node (lf 8929188018558074372242) (lf 12818186276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 111063962566726) (lf 16712130743) (lf 16712130743)) (lf 136350381572124)))) (node (node (node (node (lf 1335429) (lf 1080971124630487086) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1008922871206674460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510330671253) (lf 778288) (lf 121510330671253) (lf 121510330671253)) (lf 8389615707)) (node (node (lf 92368641532036) (lf 1080943082922541072) (lf 92368641532036) (lf 92368641532036)) (node (lf 16308953267) (lf 95665833590830) (lf 16308953267) (lf 16308953267)) (node (lf 1843297) (lf 7748461248061741924360) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 936828446616682632) (lf 9150666003643397701648) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 565315) (lf 14362001466) (lf 565315) (lf 565315)) (node (lf 16175112361) (lf 101158828245028) (lf 16175112361) (lf 16175112361)) (lf 3293509)) (node (node (lf 10478164982626875817996) (lf 16107044888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 131405532717199) (lf 8265105228598277226574) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248952529) (lf 13288128560) (lf 17248952529) (lf 17248952529)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 1335354) (lf 4630585349) (lf 4630585349)) (node (lf 10920724719606218145800) (lf 8264961092519480180776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1108007568553951430) (lf 14093639762) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007727)) (node (node (lf 7453250302387237781643) (lf 8264925050528321617936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 8265096203806836424750) (lf 31339772796951) (lf 31339772796951)) (node (lf 942183) (lf 666609713080860684) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 14161207443) (lf 92363808899096) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 16107044936) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1062957271447273508) (lf 15906726059) (lf 15906726059)) (lf 3277139)) (node (node (lf 1319055) (lf 1117012562409111576) (lf 1319055) (lf 1319055)) (node (lf 62127843385361) (lf 9150666042126304673878) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 114361155321906) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954852740864573456))) (node (node (node (lf 4764803079) (lf 16643981347) (lf 4764803079) (lf 4764803079)) (node (lf 1941675) (lf 113260972589096) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 7453151213295266594824) (lf 120410684874907) (lf 120410684874907)) (lf 1958079)) (node (node (lf 5301723143) (lf 963849490866323472) (lf 5301723143) (lf 5301723143)) (node (lf 9076653868811560468630) (lf 12214403126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990819) (lf 7674674273965792755724) (lf 1990819) (lf 1990819)) (lf 3326251)) (node (node (lf 1677910023) (lf 95665833492504) (lf 1677910023) (lf 1677910023)) (node (lf 40136939708425) (lf 1117024657037197384) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302051044) (lf 7305739406784581795878) (lf 131957302051044) (lf 131957302051044)) (lf 3162467)) (node (node (lf 270361) (lf 1008901980485435420) (lf 270361) (lf 270361)) (node (lf 102158438002440724053245970) (lf 9127583752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498644) (lf 120958627840056) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 116553870237720))) (node (node (node (lf 22541129293831) (lf 819734300642705424) (lf 22541129293831) (lf 22541129293831)) (node (lf 1071961176664227982) (lf 1008898683830009896) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 91268592222216) (lf 68725718556701) (lf 68725718556701)) (lf 141303889133792)) (node (node (lf 44531361882121) (lf 123154966773776) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 7896134305132256542774) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449927719) (lf 945837291111579668) (lf 7449927719) (lf 7449927719)) (lf 3440955)) (node (node (lf 10330428900450345598996) (lf 136347495383064) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1053955576127045770) (lf 119861129461846) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8855513644349823500462) (lf 882803388063301680) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342709)) (node (node (lf 10773348921001831055364) (lf 117653516124188) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132995625029) (lf 108864469516324) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 129755660517446) (lf 16577781943) (lf 16577781943)) (lf 11274616867)))) (node (node (node (node (lf 1335431) (lf 1116999921649516590) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1117024657037197340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098999269653364884) (lf 11946156082) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250203)) (node (node (lf 5033271307) (lf 92368640737296) (lf 5033271307) (lf 5033271307)) (node (lf 1515699) (lf 1116988373153153070) (lf 1515699) (lf 1515699)) (node (lf 12987084341976450596896) (lf 107761266884616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293461)) (node (node (lf 1543675923) (lf 95660598853656) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 1008922871206674490) (lf 1614019) (lf 1614019)) (node (lf 131956832239784) (lf 120952453464100) (lf 131956832239784) (lf 131956832239784)) (lf 3457353)) (node (node (lf 270359) (lf 981897974504865816) (lf 270359) (lf 270359)) (node (lf 8781650092566125297806) (lf 8265123242996786741326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 990907372917112880) (lf 7852679219) (lf 7852679219)) (lf 3539327))) (node (node (node (lf 2483200005) (lf 117660831105096) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 92363809046568) (lf 11342766217) (lf 11342766217)) (node (lf 9076798001593970114710) (lf 15839256684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 909407)) (node (node (lf 1206973497100812292) (lf 819734300911386640) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512781245968597014) (lf 9150566940944269787182) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1925349) (lf 828739301008506892) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 1008898681950502936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687899719) (lf 981897974504865864) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846250155) (lf 13959299108) (lf 16846250155) (lf 16846250155)) (lf 3424599)) (node (node (lf 1564827) (lf 1117024657037197336) (lf 1564827) (lf 1564827)) (node (lf 132505178595473) (lf 1080987064193646688) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867109) (lf 107764488110136) (lf 68727597867109) (lf 68727597867109)) (lf 1116999919636250640))) (node (node (node (lf 79187223900077411688054791) (lf 1117005970372755534) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1433647) (lf 123156577386536) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 74770012209160) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067569)) (node (node (lf 11745239183) (lf 79173159174160) (lf 11745239183) (lf 11745239183)) (node (lf 8120639543) (lf 1008906378532159542) (lf 8120639543) (lf 8120639543)) (node (lf 7315693637) (lf 107761535320076) (lf 7315693637) (lf 7315693637)) (lf 3211569)) (node (node (lf 5838659591) (lf 954863182198259736) (lf 5838659591) (lf 5838659591)) (node (lf 1477224663142154248) (lf 117661569302606) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584210991) (lf 9002893904764476096550) (lf 7584210991) (lf 7584210991)) (lf 3244397)) (node (node (lf 794657) (lf 100060390408220) (lf 794657) (lf 794657)) (node (lf 133605092925651) (lf 891817738975625228) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147447) (lf 9002902928456405270596) (lf 8121147447) (lf 8121147447)) (lf 136350381572120))) (node (node (node (lf 40134926016521) (lf 927820693310210064) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703087) (lf 100067235512366) (lf 7583703087) (lf 7583703087)) (node (lf 15034196186) (lf 8707628889501600137224) (lf 15034196186) (lf 15034196186)) (lf 3293443)) (node (node (lf 82209907429036952849072140) (lf 7896134284241535614992) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1414197357163462682) (lf 8855392018564662329398) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 2023655) (lf 107762072190996) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 1946378259) (lf 116553870278680) (lf 1946378259) (lf 1946378259)) (node (lf 44535523139599) (lf 14362312790) (lf 44535523139599) (lf 44535523139599)) (node (lf 13577380161132323242064) (lf 891813885987192880) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3449251)) (node (node (lf 56628003266567) (lf 8322088988) (lf 56628003266567) (lf 56628003266567)) (node (lf 46734814781461) (lf 134153237332004) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 120959835799626) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 927833893154439208))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 15033171996) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135043605) (lf 105015306240048) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130805) (lf 134154378182736) (lf 16712130805) (lf 16712130805))) (node (node (lf 92918464454791) (lf 1116971880478343184) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703057) (lf 819750798014988334) (lf 7583703057) (lf 7583703057)) (node (lf 778331) (lf 945830694041813000) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 114908697059465) (lf 8043735258429244735504) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825606689) (lf 9150593966940080570422) (lf 3825606689) (lf 3825606689)) (node (lf 16577781959) (lf 120956211920916) (lf 16577781959) (lf 16577781959)) (lf 3506497)) (node (node (lf 14698111115) (lf 136347495497752) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929432590) (lf 131956428636256) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132188794928) (lf 990893079265738800) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3375485))) (node (node (node (lf 1335443) (lf 12215148598) (lf 1335443) (lf 1335443)) (node (lf 31339370061863) (lf 7822203205952626606120) (lf 31339370061863) (lf 31339370061863)) (node (lf 65426781003847) (lf 13154902084) (lf 65426781003847) (lf 65426781003847)) (lf 14020102025499227619436)) (node (node (lf 11476770955) (lf 6715398548333900709904) (lf 11476770955) (lf 11476770955)) (node (lf 1515669) (lf 123156980039726) (lf 1515669) (lf 1515669)) (node (lf 1153045214564941984) (lf 8707773004689676255240) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375389)) (node (node (lf 5570256915) (lf 113254932381720) (lf 5570256915) (lf 5570256915)) (node (lf 11953940559313576148996) (lf 131949717749818) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 882806686598234148) (lf 8255283307) (lf 8255283307)) (lf 3342667)) (node (node (lf 778267) (lf 1080980466318344216) (lf 778267) (lf 778267)) (node (lf 62127843434569) (lf 8265123246295321624660) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662547) (lf 16375513136) (lf 16443662547) (lf 16443662547)) (lf 878297594512916496))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (node (lf 10994736874783047434250) (lf 11274879016) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 630578717038575624) (lf 121510733439179) (lf 121510733439179)) (lf 2105535)) (node (node (lf 9731940485) (lf 8043600150440423374864) (lf 9731940485) (lf 9731940485)) (node (lf 135802102669479) (lf 1080959576402952238) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990887) (lf 93467883945996) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 46731190542357) (lf 95661404307480) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023109831) (lf 1117009263874179144) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930661) (lf 1099008059235991588) (lf 68727060930661) (lf 68727060930661)) (lf 3375457)) (node (node (lf 8191210140627507527822) (lf 954855485616750620) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1080987069898670224) (lf 666607518017028104) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905641320661) (lf 8707755016679445807160) (lf 136905641320661) (lf 136905641320661)) (lf 95660598911000))) (node (node (node (lf 11208351879) (lf 116561319788628) (lf 11208351879) (lf 11208351879)) (node (lf 11142328842871013457934) (lf 8855364989270316662824) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 68725987057755) (lf 936823494652755976) (lf 68725987057755) (lf 68725987057755)) (lf 1056889)) (node (node (lf 13892706439) (lf 1080943082922901520) (lf 13892706439) (lf 13892706439)) (node (lf 8120639513) (lf 116560447045686) (lf 8120639513) (lf 8120639513)) (node (lf 1941733) (lf 9003001976861882023948) (lf 1941733) (lf 1941733)) (lf 3309875)) (node (node (lf 14429642887) (lf 100063880069144) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519691862294538) (lf 13825441870) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194319) (lf 828755793683021866) (lf 16175194319) (lf 16175194319)) (lf 3457393)) (node (node (lf 352291) (lf 1116992771199516700) (lf 352291) (lf 352291)) (node (lf 133605092909203) (lf 882810540257738772) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130803) (lf 129755526299716) (lf 16712130803) (lf 16712130803)) (lf 116561319460892)))) (node (node (node (node (lf 1106053) (lf 963877534318641198) (lf 1106053) (lf 1106053)) (node (lf 127005875314855) (lf 963883575726948380) (lf 127005875314855) (lf 127005875314855)) (node (lf 134704470319301) (lf 114362027737136) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114361) (lf 129757136912476) (lf 16712114361) (lf 16712114361))) (node (node (lf 756683911430455428) (lf 79169669267472) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11289920813158002606098) (lf 1008901980485533742) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 7231952413996934955016) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 114909770817673) (lf 8855446040869469945872) (lf 114909770817673) (lf 114909770817673)) (node (lf 175930450772000) (lf 1116992771468492854) (lf 175930450772000) (lf 175930450772000)) (node (lf 16175128745) (lf 936839987327189028) (lf 16175128745) (lf 16175128745)) (lf 3195205)) (node (node (lf 51129237020685) (lf 14362001432) (lf 51129237020685) (lf 51129237020685)) (node (lf 131405666967751) (lf 16107143280) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952557) (lf 13153894448) (lf 17248952557) (lf 17248952557)) (lf 3506557))) (node (node (node (lf 872488965) (lf 1116992774085738550) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 100066832859176) (lf 26940786647049) (lf 26940786647049)) (node (lf 135804116164807) (lf 13557555274) (lf 135804116164807) (lf 135804116164807)) (lf 1056879)) (node (node (lf 11476885643) (lf 7600842263873569800208) (lf 11476885643) (lf 11476885643)) (node (lf 134152768077972) (lf 8265069182209072152622) (lf 134152768077972) (lf 134152768077972)) (node (lf 876645) (lf 129751499767816) (lf 876645) (lf 876645)) (lf 3490077)) (node (node (lf 12013707411) (lf 136347495137304) (lf 12013707411) (lf 12013707411)) (node (lf 116561454579844) (lf 14362001480) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040960235) (lf 1062950674377408548) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 10551960966120767406094) (lf 1080981565829988376) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 107764085456946) (lf 16846315731) (lf 16846315731)) (lf 10939924496))) (node (node (node (lf 882786900221427845) (lf 15033720928) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15771984011) (lf 1080956277062434856) (lf 15771984011) (lf 15771984011)) (node (lf 121510733373595) (lf 6272559592575707807752) (lf 121510733373595) (lf 121510733373595)) (lf 2023663)) (node (node (lf 3154255887) (lf 819734305340571664) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925158) (lf 954863182198292534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925315) (lf 7231925394598193938444) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 14295408773) (lf 1008901980485435416) (lf 14295408773) (lf 14295408773)) (node (lf 1035941177349128326) (lf 1080987063388209224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441600868452) (lf 945847186716229670) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3490145)) (node (node (lf 270365) (lf 95662343831580) (lf 270365) (lf 270365)) (node (lf 63227757764691) (lf 882810539452432392) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712114405) (lf 9002947957855609290808) (lf 16712114405) (lf 16712114405)) (lf 13086818328))) (node (node (node (lf 13356032135) (lf 1117015863829921888) (lf 13356032135) (lf 13356032135)) (node (lf 855780147877691534) (lf 954855488301465640) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 747672308155727880) (lf 68725987057749) (lf 68725987057749)) (lf 17249018097)) (node (node (lf 26939175854093) (lf 116557896908816) (lf 26939175854093) (lf 26939175854093)) (node (lf 136901614297257) (lf 131953610063926) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906676933) (lf 747678905225494548) (lf 15906676933) (lf 15906676933)) (lf 3309881)) (node (node (lf 31337759285257) (lf 116553870163992) (lf 31337759285257) (lf 31337759285257)) (node (lf 129206509461643) (lf 131955623329876) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 114360618450986) (lf 16040911055) (lf 16040911055)) (lf 3178869)) (node (node (lf 1466531) (lf 589852) (lf 1466531) (lf 1466531)) (node (lf 8929206032956583854226) (lf 105015708942372) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 114362497499206) (lf 16577880279) (lf 16577880279)) (lf 92369915953192)))) (node (node (node (node (lf 1597573) (lf 1116988373152940067) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1080980466318344220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 134705007206549) (lf 120959097602096) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675)) (node (node (lf 1138699) (lf 1116971880478375952) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 11677532206) (lf 16308920467) (lf 16308920467)) (node (lf 12986944728738600452128) (lf 101164197019656) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522833)) (node (node (lf 936836693155233932) (lf 1080943083728535568) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 581699) (lf 16107044922) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 107756703318052) (lf 16711983273) (lf 16711983273)) (lf 3342661)) (node (node (lf 10478164980977407000588) (lf 16643981336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 131405532684431) (lf 8855401038958056620110) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731837136) (lf 13556596784) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3408255))) (node (node (node (lf 1409392645) (lf 1335368) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218129416) (lf 8855256902879259574312) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 999917328870719638) (lf 14765514844) (lf 999917328870719638) (lf 999917328870719638)) (lf 1007711)) (node (node (lf 1155085) (lf 8855220860888101011472) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 8855392014166615818286) (lf 65424633159703) (lf 65424633159703)) (node (lf 942187) (lf 666609713886167052) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 12013756563) (lf 11274616856) (lf 12013756563) (lf 12013756563)) (node (lf 47834058006599) (lf 16643981384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040943819) (lf 1098986069003108388) (lf 16040943819) (lf 16040943819)) (lf 3293523)) (node (node (lf 1564833) (lf 1080987063388209176) (lf 1564833) (lf 1564833)) (node (lf 62128917192721) (lf 9150593986731289870426) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 7305793459875714990136) (lf 2007157) (lf 2007157)) (lf 954870333050617872))) (node (node (node (lf 4764852231) (lf 16643981379) (lf 4764852231) (lf 4764852231)) (node (lf 15906201741) (lf 116559507521576) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855771) (lf 81372987424776) (lf 138003407855771) (lf 138003407855771)) (lf 9445859000902036996286)) (node (node (lf 5301985295) (lf 1008885487811117072) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 927841584031531062) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 101164465455116) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 3691192343) (lf 100059450884120) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453641) (lf 131949717749832) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7674674288259443916838) (lf 1957999) (lf 1957999)) (lf 3309923)) (node (node (lf 6509830169) (lf 1080959575597105180) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020455122562727954) (lf 105012755988492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 129754720993336) (lf 2023543) (lf 2023543)) (lf 117658683621400))) (node (node (node (lf 40133852209159) (lf 79168729710608) (lf 40133852209159) (lf 40133852209159)) (node (lf 8781505959233624260750) (lf 1080956277868068904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890978005) (lf 7231889363602151653384) (lf 123709890978005) (lf 123709890978005)) (lf 3162371)) (node (node (lf 44533509398541) (lf 131951059927056) (lf 44533509398541) (lf 44533509398541)) (node (lf 67623924949035) (lf 8265069186607118663734) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798631) (lf 9932505108) (lf 7986798631) (lf 7986798631)) (lf 3473723)) (node (node (lf 10330428900450345598984) (lf 8321974296) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1053962173196812426) (lf 123159664394326) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 945853783786012720) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 1315106069256880132) (lf 123151745351708) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045651) (lf 114355585286180) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 134153707094086) (lf 16577650871) (lf 16577650871)) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 95668451377198) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 131949717749788) (lf 1384489) (lf 1384489)) (node (lf 1098995421161226388) (lf 936849883938816056) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 138004951548122)) (node (node (lf 5033287691) (lf 7822176171160722800656) (lf 5033287691) (lf 5033287691)) (node (lf 16443187379) (lf 113261375242286) (lf 16443187379) (lf 16443187379)) (node (lf 141302345474257) (lf 7453376393276635529224) (lf 141302345474257) (lf 141302345474257)) (lf 3326229)) (node (node (lf 1812111379) (lf 100059182235672) (lf 1812111379) (lf 1812111379)) (node (lf 1630403) (lf 1080983764853276730) (lf 1630403) (lf 1630403)) (node (lf 136354878750888) (lf 129749620228132) (lf 136354878750888) (lf 136354878750888)) (lf 3162443)) (node (node (lf 270351) (lf 1008919572671741976) (lf 270351) (lf 270351)) (node (lf 8781650092566125265038) (lf 8855419053356566134862) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896947) (lf 1062964968028782640) (lf 7986896947) (lf 7986896947)) (lf 1335363))) (node (node (node (lf 4630683653) (lf 119857706909768) (lf 4630683653) (lf 4630683653)) (node (lf 12416524425) (lf 11274764328) (lf 12416524425) (lf 12416524425)) (node (lf 1794139) (lf 15838576735) (lf 1794139) (lf 1794139)) (lf 14093889000144529899614)) (node (node (lf 1206980094371930122) (lf 100065222246416) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 101717107957927) (lf 8855446057362144362542) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990885) (lf 882782497342259212) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 1220629) (lf 1080956277062172696) (lf 1220629) (lf 1220629)) (node (lf 47833655336967) (lf 1008919572671742024) (lf 47833655336967) (lf 47833655336967)) (node (lf 15772246187) (lf 14093533220) (lf 15772246187) (lf 15772246187)) (lf 3359067)) (node (node (lf 1826971) (lf 131949717749784) (lf 1826971) (lf 1826971)) (node (lf 132506252353681) (lf 1117024657305698416) (lf 132506252353681) (lf 132506252353681)) (node (lf 68727597867093) (lf 8707746009480191049784) (lf 68727597867093) (lf 68727597867093)) (lf 89619862355984))) (node (node (node (lf 9597689991) (lf 981901280086278228) (lf 9597689991) (lf 9597689991)) (node (lf 26941189349415) (lf 131952670539816) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029609626) (lf 828737101985251336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067553)) (node (node (lf 13892722831) (lf 9664266256) (lf 13892722831) (lf 13892722831)) (node (lf 31339772715033) (lf 1080963973643829302) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 8707745985290935238668) (lf 7315693605) (lf 7315693605)) (lf 3244337)) (node (node (lf 5838921751) (lf 981884780365135896) (lf 5838921751) (lf 5838921751)) (node (lf 58829979607051) (lf 119860592590926) (lf 58829979607051) (lf 58829979607051)) (node (lf 7449927727) (lf 108862791794726) (lf 7449927727) (lf 7449927727)) (lf 3260781)) (node (node (lf 15100813457) (lf 12214255644) (lf 15100813457) (lf 15100813457)) (node (lf 118211795902611) (lf 12818939916) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986896951) (lf 111063828348996) (lf 7986896951) (lf 7986896951)) (lf 92369915805724))) (node (node (node (lf 40134926082057) (lf 963849490866044944) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688721) (lf 7600878309163263246382) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832845012) (lf 9002776794681489833992) (lf 14832845012) (lf 14832845012)) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 8043708236831480463376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1414197357163397146) (lf 954863184882860086) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1892551) (lf 108861583835156) (lf 1892551) (lf 1892551)) (lf 3375425)) (node (node (lf 3959660571) (lf 117653516124184) (lf 3959660571) (lf 3959660571)) (node (lf 61028197556295) (lf 123159932829786) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242032) (lf 909828284765110320) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506553)) (node (node (lf 56628540137479) (lf 13825064988) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327135158293) (lf 12819152934) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259515448) (lf 134153975529546) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 548871) (lf 11677491246) (lf 548871) (lf 548871)) (node (lf 96218610196615) (lf 16107044892) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330785989) (lf 105015708942384) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130745) (lf 120960372670546) (lf 16712130745) (lf 16712130745))) (node (node (lf 92918464454789) (lf 79173158895632) (lf 92918464454789) (lf 92918464454789)) (node (lf 11216124826914795094032) (lf 11677417518) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 778327) (lf 9127198728) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 88520417976457) (lf 8855391997673941401616) (lf 88520417976457) (lf 88520417976457)) (node (lf 8657510449) (lf 1008906380411404342) (lf 8657510449) (lf 8657510449)) (node (lf 16577781927) (lf 129752305074196) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 119857170497674) (lf 8322088984) (lf 119857170497674) (lf 119857170497674)) (node (lf 114912858300615) (lf 136354475212896) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194349) (lf 1062950674377408560) (lf 16175194349) (lf 16175194349)) (lf 3391869))) (node (node (node (lf 1597587) (lf 12214362166) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 783718702461075496) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834326425623) (lf 13154115652) (lf 47834326425623) (lf 47834326425623)) (lf 14020102025499227619420)) (node (node (lf 13624254603) (lf 783705503892357136) (lf 13624254603) (lf 13624254603)) (node (lf 2007225) (lf 131953073193006) (lf 2007225) (lf 2007225)) (node (lf 9445746397716005126304) (lf 114358336749576) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391773)) (node (node (lf 5570453523) (lf 116553869918232) (lf 5570453523) (lf 5570453523)) (node (lf 97926681115941660810297348) (lf 136347764326458) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 891813885987192868) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 188431) (lf 1117009263874179096) (lf 188431) (lf 188431)) (node (lf 44535523123217) (lf 8855446078252865290324) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 1098999263142838320) (lf 16443662515) (lf 16443662515)) (lf 878301992559493136))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 927833887450136616) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139091) (lf 630578717843881992) (lf 138003542139091) (lf 138003542139091)) (lf 2056439)) (node (node (lf 79174300680324) (lf 8264961079325340647440) (lf 79174300680324) (lf 79174300680324)) (node (lf 100617327796375) (lf 1116988373421981742) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892547) (lf 828739301008605196) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 10182981044251920580612) (lf 95662343831576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 118211393151111) (lf 116556554731592) (lf 118211393151111) (lf 118211393151111)) (node (lf 1639371844329750628) (lf 828753594659766310) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408225)) (node (node (lf 1318945) (lf 1008898681950502940) (lf 1318945) (lf 1318945)) (node (lf 131956429430928) (lf 105012487553032) (lf 131956429430928) (lf 131956429430928)) (node (lf 16712114419) (lf 111063023042616) (lf 16712114419) (lf 16712114419)) (lf 95662008287256))) (node (node (node (lf 13355835527) (lf 1117010368419266646) (lf 13355835527) (lf 13355835527)) (node (lf 11142328842871013425166) (lf 8265096200508301541416) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 53332555816989) (lf 9127100424) (lf 53332555816989) (lf 53332555816989)) (lf 8657969249)) (node (node (lf 13892968591) (lf 1116971880478736400) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750265880) (lf 117659958689846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2007269) (lf 81367081975828) (lf 2007269) (lf 2007269)) (lf 3359031)) (node (node (lf 14429905047) (lf 4832313368) (lf 14429905047) (lf 14429905047)) (node (lf 99740291233317385788735498) (lf 117661971955796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 11408900138) (lf 16175194287) (lf 16175194287)) (lf 3482023)) (node (node (lf 417827) (lf 475164) (lf 417827) (lf 417827)) (node (lf 8929206034056162730178) (lf 12819005460) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 134153572876356) (lf 16712130791) (lf 16712130791)) (lf 123156241842204)))) (node (node (node (node (lf 1138821) (lf 1080959575597105187) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 1008919572671741980) (lf 100617059360903) (lf 100617059360903)) (node (lf 117112149942421) (lf 115461539381296) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249018041) (lf 134155183489116) (lf 17249018041) (lf 17249018041))) (node (node (lf 92368171745412) (lf 9663905808) (lf 92368171745412) (lf 92368171745412)) (node (lf 11289920815357025861650) (lf 1080959575597203502) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 7305739390291907379208) (lf 1827031) (lf 1827031)) (lf 3326221)) (node (node (lf 720655664502898824) (lf 9150593946049359642640) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1441222253261226016) (lf 589882) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16711999657) (lf 11140382756) (lf 16711999657) (lf 16711999657)) (lf 3227973)) (node (node (lf 10477894764999764770828) (lf 14630469656) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 131405532717255) (lf 16644014200) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177937) (lf 990899676335603760) (lf 16175177937) (lf 16175177937)) (lf 3539325))) (node (node (node (lf 1409359877) (lf 1116999922186387510) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 7600878305864728363048) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211661586583) (lf 13556768842) (lf 118211661586583) (lf 118211661586583)) (lf 1056863)) (node (node (lf 13624369291) (lf 7822203192758487072784) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 134149546344456) (lf 942181) (lf 942181)) (lf 3522845)) (node (node (lf 14161191059) (lf 819747494782369816) (lf 14161191059) (lf 14161191059)) (node (lf 125357547602052) (lf 14630469704) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 891820483057057828) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 1319067) (lf 1008926169741606936) (lf 1319067) (lf 1319067)) (node (lf 62128917192777) (lf 9150566962934502342742) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315699) (lf 8707746006181656166450) (lf 16846315699) (lf 16846315699)) (lf 927831143100301328))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 1116985074618269736) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003542139035) (lf 6567707497755597504520) (lf 138003542139035) (lf 138003542139035)) (lf 2023615)) (node (node (lf 5301739535) (lf 9664151568) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651925142) (lf 1080963973643714614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925283) (lf 7231952416195958210572) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 116558232961156) (lf 1080959575597105176) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575395639430) (lf 1117015860944044104) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177963) (lf 11140464678) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 6509830173) (lf 11677319196) (lf 6509830173) (lf 6509830173)) (node (lf 47834460741651) (lf 945860934235734024) (lf 47834460741651) (lf 47834460741651)) (node (lf 16712114389) (lf 115461069619256) (lf 16712114389) (lf 16712114389)) (lf 286744))) (node (node (node (lf 7305658333200028598407) (lf 79166716444688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260774) (lf 9150566937645734903848) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 6789149491433807593480) (lf 53332555767837) (lf 53332555767837)) (lf 17249018081)) (node (node (lf 26939175854089) (lf 117657408552976) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 136351656640566) (lf 16711622825) (lf 16711622825)) (node (lf 16443547845) (lf 93468420816916) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 84626873552489231146975240) (lf 123151745237016) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1053962173398212802) (lf 136353669906516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 120957688315946) (lf 16040911023) (lf 16040911023)) (lf 3277173)) (node (node (lf 1315073083908046852) (lf 113254932742172) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 115462009143366) (lf 16577880247) (lf 16577880247)) (lf 92369916067880)))) (node (node (node (node (lf 1138823) (lf 1116988376039227438) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 1080987063388209180) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1098999269653364932) (lf 134153237332016) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8255135803)) (node (node (lf 1006739467) (lf 756683906128085008) (lf 1006739467) (lf 1006739467)) (node (lf 133602945163411) (lf 1008901980485648430) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450695200) (lf 8707691939896383438856) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3178773)) (node (node (lf 936836693155233928) (lf 1116971880747565072) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 614467) (lf 16643981370) (lf 614467) (lf 614467)) (node (lf 16712081577) (lf 114354578391076) (lf 16712081577) (lf 16712081577)) (lf 3162439)) (node (node (lf 10478164982626875768844) (lf 1015832) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8781650092566125297862) (lf 9150548944137946316878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 13959299120) (lf 1990771) (lf 1990771)) (lf 3473791))) (node (node (node (lf 2483134469) (lf 589891) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335497) (lf 9150404808059149271080) (lf 101716168335497) (lf 101716168335497)) (node (lf 1108007568553951382) (lf 14764728412) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 974959)) (node (node (lf 15944059559947) (lf 9150368766067990708240) (lf 15944059559947) (lf 15944059559947)) (node (lf 11437233557518980268054) (lf 8855401021365870575662) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 106994141370981130044981282) (lf 7231790286609372577804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 14161240211) (lf 927833887449874456) (lf 14161240211) (lf 14161240211)) (node (lf 56630151028807) (lf 1015880) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943787) (lf 13288128548) (lf 16040943787) (lf 16040943787)) (lf 3342675)) (node (node (lf 1269911) (lf 1117015860944044056) (lf 1269911) (lf 1269911)) (node (lf 132506252353743) (lf 9150666044325327929434) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867123) (lf 7453367412465659838520) (lf 68727597867123) (lf 68727597867123)) (lf 963877532305375248))) (node (node (node (lf 2617434119) (lf 1335420) (lf 2617434119) (lf 2617434119)) (node (lf 1941645) (lf 117659019165736) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675210) (lf 8707529810309797806088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105473)) (node (node (lf 9731956875) (lf 1080943082922786832) (lf 9731956875) (lf 9731956875)) (node (lf 3825655849) (lf 954863182198407222) (lf 3825655849) (lf 3825655849)) (node (lf 1876069) (lf 8117396131735627300876) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 5838675991) (lf 100060390408216) (lf 5838675991) (lf 5838675991)) (node (lf 44535120437257) (lf 136347764326472) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 101166210285606) (lf 7584211047) (lf 7584211047)) (lf 3342691)) (node (node (lf 270353) (lf 1116988373152940060) (lf 270353) (lf 270353)) (node (lf 102158438020456222074355730) (lf 860288693293219852) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147495) (lf 134152767569976) (lf 8121147495) (lf 8121147495)) (lf 117660831105048))) (node (node (node (lf 22541666230281) (lf 79169669234704) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719401) (lf 819750793585803310) (lf 3288719401) (lf 3288719401)) (node (lf 123160135155924) (lf 7453250292487068925960) (lf 123160135155924) (lf 123160135155924)) (lf 3187075)) (node (node (lf 44533509398537) (lf 136349106503696) (lf 44533509398537) (lf 44533509398537)) (node (lf 1414162721943142426) (lf 8855364996966898057270) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6912794663) (lf 97866467393556) (lf 6912794663) (lf 6912794663)) (lf 3506491)) (node (node (lf 10330428900450345582600) (lf 589848) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 11945787440) (lf 62129856946225) (lf 62129856946225)) (lf 3375481)) (node (node (lf 1368103) (lf 131948912115740) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 1564708) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 114362765934666) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 11274838056)))) (node (node (node (node (lf 1204363) (lf 107214061666350) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 783718698031890472) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002017000365523092) (lf 12819300408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084845)) (node (node (lf 5033517067) (lf 8264898028930557345808) (lf 5033517067) (lf 5033517067)) (node (lf 1466517) (lf 116559910174766) (lf 1466517) (lf 1466517)) (node (lf 123709890896033) (lf 108860778528776) (lf 123709890896033) (lf 123709890896033)) (lf 3375385)) (node (node (lf 3422724115) (lf 3892543512) (lf 3422724115) (lf 3422724115)) (node (lf 1663171) (lf 1117012562409111610) (lf 1663171) (lf 1663171)) (node (lf 136355549855912) (lf 134148203610148) (lf 136355549855912) (lf 136355549855912)) (lf 3244363)) (node (node (lf 778273) (lf 1080977167783411736) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 9150566958536455831630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 1098993765584617520) (lf 7718199347) (lf 7718199347)) (lf 89619861536784))) (node (node (node (lf 4630814725) (lf 123156241842248) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 1008898681950650408) (lf 101166412513416) (lf 101166412513416)) (node (lf 51133398278219) (lf 16376127604) (lf 51133398278219) (lf 51133398278219)) (lf 2105595)) (node (node (lf 1206980094170578948) (lf 7600878292670588829712) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101717107957911) (lf 9150593962542034059310) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876163) (lf 9395535884) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 15944596496403) (lf 1116985074618007576) (lf 15944596496403) (lf 15944596496403)) (node (lf 56630687948871) (lf 1117005965339246664) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 14764703780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1237135) (lf 136347764326424) (lf 1237135) (lf 1237135)) (node (lf 131956429430990) (lf 12818571312) (lf 131956429430990) (lf 131956429430990)) (node (lf 13724936103172250681444) (lf 9002893914660080746552) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212048400400))) (node (node (node (lf 10134560903) (lf 1008922875703066708) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 136350717116456) (lf 26941189349391) (lf 26941189349391)) (node (lf 9224371956382669815962) (lf 882780298319003656) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056893)) (node (node (lf 11745222795) (lf 954842291477479440) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 1116992771199664182) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564549) (lf 108861046964236) (lf 7852564549) (lf 7852564549)) (lf 3309873)) (node (node (lf 12282159251) (lf 1008906378532012056) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519692063694914) (lf 123159127523406) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449731119) (lf 114360350015526) (lf 7449731119) (lf 7449731119)) (lf 3342701)) (node (node (lf 15033704592) (lf 954863182198259740) (lf 15033704592) (lf 15033704592)) (node (lf 133605361361107) (lf 9396019212) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798679) (lf 114362363281476) (lf 7986798679) (lf 7986798679)) (lf 100066497314844))) (node (node (node (lf 79790579942186610048679940) (lf 981863889643962384) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670225) (lf 8264961095818015064110) (lf 3288670225) (lf 3288670225)) (node (lf 15034196180) (lf 801715503818473480) (lf 15034196180) (lf 15034196180)) (lf 3326211)) (node (node (lf 82209907429036952849055752) (lf 8265069165716397735952) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11585104749883086422042) (lf 8265105215404137693238) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1892519) (lf 111060607123476) (lf 1892519) (lf 1892519)) (lf 3408193)) (node (node (lf 6107144219) (lf 119852807815192) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 131956025983066) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510795824) (lf 936849882931986480) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3539321)) (node (node (lf 88859811120685952419553314) (lf 14227767324) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327672045637) (lf 860288695306485802) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693419988264583224) (lf 115462680232016) (lf 1693419988264583224) (lf 1693419988264583224)) (lf 92369916493864))))))
set_option maxRecDepth 524288 in
private def p27288 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ae243842a870312241c0438589120e121b0c31706c10d9618b836486bf0c5c1af43d586320f52776c483092d125624184949dbf076c76f4ec783d23b1a51bc1eb146d39d63358e7486e30c7c1b8470d8b621c32745c31f1d1539761898e5c9ccb13747324e91863e3a42197c31b065d392618d8e489d13123474440938606024a137c30304dd09d61818274873f12441cf4457891a115a196c31b06590cc618d833086570c6c195436f863e0dba1ccc49107310e5e2488396873b12441ce42cd86020b32168c30105a10b4e18082d287cf0c841f3421983d2086210ac1e90429086e0f4821a87df0c841f743e986420fa21a7c31d069d10ee247843a8873123c21c4437891e10da165c30105950b3e18082ce853307b414c424f83d6093a1a6c31d06990d2618e834886970c741a54373863e0dca1bac31f06e90fb619083ec8867123c2194435891e10d2252c48b0949117e246845e88b7123422d4459891a116222ec48d08b9128e24584a28943122c25044a78916129a72ac48f1ca939be1808e6e9dd7012471642c383d20b0a774c11700ca085a350c74904e31dec35042138426086428182708d671acc0d646cb8ef61b2a374c77b0dd13b9e2e083270e261dc2772c69b0ee13b8e07180df00510c9e18983269dc3131c00e82169dbf120c33584969dbb19ac237814512c63a5476c4ec19d820ff41fc8cfa9d83340c2028de094573b0449982d914553b061708ec087d70c841f54edb8606036c0494ed9839a3b5e0be81909dab035c0e24ed389ca1472357c7090d5d3b2e0ed8eca8937120c24d4ed189fe1472767c5630ac21352766c7490ef31dec3bc49638906073c2378496925f0b8c17282db125d0fae2d883ea927f258c49f43eb82720faa765c4830cd6125c73d830c946f0c7c29e84d48da714a404c84b7048a1d5c37d86d292c70b8416c8a36927f258c16b893e811300640444ec99a7a0fcc6984ec780c20862762c5070a061952146c1e705193b0e19083ea9d830b5c4ab46858e861a1275fc1e909fe085275ec0cd04cd09ce18182729d7709bc75cc56f0ad61352123c1e50132091a75bcb7f171a11945c24eb580723ace26d83288e271d0c3894eb1824200ec1fe8e571d5f393c0a3469b8e861a6a34ec6fb0d393ab626184c50c39387e2848e1e8737122c1dc80dd07353aae06d81149d53197c1854ea789ba14a40f280991cca0914752c6cd0d713a8e0ee8e929d43181c30786549d3f027c12246e18492092c1ba41198f021b82089c1190366044a74ece9d09c213746f44e9d9a66136469a4e9b845a089c6854e999a2a088c6a4470d82720fba341c6830e193a5e0198324852f00a47128297059d0dc605383708dab1e4c36a4e958e8e1a9e3c486a69d27036c08b421783d2085a748c0a706e5387e0f48e1e9d1f14e41b9836f0042186426a40fb834603ea746c17f088538de24880e71c6d3a2e05383749d1318641ef845a9d0f14e426a4e7b8e0a1d363a7874c9ceb076c1874e718c2e060417d432f80960cba6e7c22319f307cc040871d8d761a0e3c186828cfb042404646778ace16520fac4d709d234ac6dd81e1007e07d42738dd70d8219f438986b90cee1c742748dbb09ca37547388cd5062634ac01f84d7097e12f41948e7b07e20fe467c8dcf1b8e0fb4293843d06ca027c73a4e858a4e371a741c43d08f93a063ad86bc9cd71ce43c9869e99f310141ff83f919f2374c6e7812f097e12f41f883f91cd539fe25b87590f021d4a0f8c1e103e139960f08e649cfb149c2a34e7b862639741948cf907f204bc6e74e798a52151a73bc1091b9539d61288d688e1f1c3c3adc7750eb539ce6b4825d1b0539c669580371bae078426b81f50626135c25f84bd0d721b0433b867d0e3a1c4c1948e5d07e20ffc1fc8cf91ba6373c09783ed087a11146e3809b0a4e0d92737c5f502ce0b3a736c1e103e939ae6e7844507d939a664a80f11b05399e2ba83c29ccb00dc0fa4e63802e003c0454e618e3a1e0435c4e5f803e003c0a74e5d89be00f420283289cb716342c386549cb30ff409081489caf13840fa4e558bea059c21b4e538632166409083d49ca30524727c6bf0d331d8434c4e4d8e3a1e043434e4b8c0a182432a4e4980920cba723c1570bb205d4722c6011c871a8c3a7877c9c8315942ca4e3d836606c4139864d05a1024e2b382728123024c00680908953122c254454d863e38f2161c4ff04720b0c03482188a93153425685489c7f149c2a54e3d8a7a02c41b94e3b89aa15cc2d186549c7304ac09481c49c6f15c41cd4e3586360e1c19784bb06e538ce18182709c6312442b8839e9c5f12441cd47338f021c7238bc6770e2d1b363c086cc8cf319e43994e2d89d238a2363c6c70f061b8a391c7230da138ae3c186c69c530c6c197426d860609b2391c67d0e451b3e36387830d9d33a667482a51a491b163c086c48d231d2c3b386909c4f05840b280289c4b058c0af80289c47033413c80fc9c4313942ca4e1f80da086270ec6ef0f261e1270ac085010e00a2409cdbb07e6373a0f9c1e103e51ee670a881304f21ee270dc27b050a229a70ccb31076a237270bc3af074a2d7a70ac27b050a1e92622c06500d20712621c27b050a22da016cc45188600b40188cb298873114625803718853116017803500763112709c1db0615) (q (ReplayFast.packedGroup 6 0x3ffe01d81ee9ffb38cc139824b041213527fdc55b076609f42c14ff983ba0ef47b84ff7895206cc7174ff58a66154a7f9c1b708bd3fc62ec815708553fbe0418fed8e3a07ca7d0c65d1f413fae33786109fd3035c06c80289e0b3c141874fe782fa185417d4fe58be60b4a7f1c66b03b20ec424d4fe18bc6057415d4fdf88e2064a7eec1570bb210a27edc6c30d693f6627183269faf11c47aa86f91dd93f56712802905220b3a7e9ce27087128461d783a314213f461d489f69d2b073c0bf84671d2a3bb27e7c2df02aa176c15d4fcd8c2a156435b4fcb82ce10ea7e4c1d502e93f1e2ec85fc9f8b11b45054133826e04cc0e24a41948229d47aa89c89f87265c23889229f830e7c1df4fbf94c228f47aa89c29f7b05540ab8ae69e8307547a04b1d8c2a184c58e4fbb80f23dba7dcc57101ce0e727cac15d1f293ede17e8fb58de21bfa290cb8b0a422e1a780c1db1e0114861d78b348a3f147c25c852081f7072c34986ad01f53ece071820f04e503be1ec843681db05f40e580ef031e03b4078868104e205ba077c6a90d4a09c433f80ef02dd3e5e2b88f969f6306fc1694faf80f205d27d6c6130c513e3e7c781909f572e1c2388a089f53010c0454fa782be0b2a395c72b0e953e9623681d51f413e8e0b384389f433bb474686269f3f033c0668aae9d1f19747474f9d9dc609ca7cdc64708b53e66190831f08b116162aa85849f2f039c1394f958bc60ae27a2cf450e513e4e0c181c49f2306e47174f8f8d5a1bda7c6c2710d013e2e35786269f1309247194f878dde19fc17d815105120b3a7c2c1b908b93e06102826f04da19347c04f83840a09cc7c0c1bf05a13dfe1ec8e549d77039c75d46d18cf61b427bec2550ced3dee7468eec9ef306e408b496384e21c041874177839e05140bb89629dfb076c77e4f77861a064c7bac6ad0e093dce79f83269ee319c42544f6f82aa05d274dc07b1d3505de35081768ebf1a3c3af4f6d8bda19522d5c5ab0ca909962af82649ed71c147b4c74d09353d9e29d824e9ecb19d47b1c6b91cd93d860be81929ebf197c1864f5d8e923d6e38c835a9eb3072c3ac8f5788e2197424c4f5582fa185417e4f5389de0cc27a8c65f061a3d3e3148f4d8ede1bfa7a5c71b0e953d2610282d1037e024a7a3c72d0ea53d1639d842a9e8701e407e45858192068c2c24f4189361a840ba432d80920cb279fc6c30e293cf604380c502253cee1858ef302e93ce671282d09e6f03541c24f3587421282799c25702253cc62a884d49e5f031406180289e5b117c22e83d908fd1d6630a817d08e219740e784830e8a1d1c37786a70ede0bf417d8191032618a43138797013214a42cd811f0a8e1d643668119096e091414685e10aba1ada795c3b5050a3bf2794c047018d3c9e06c81168f1f156c13d8f090ed61602357c6af0f1d3c960c0861705f93c8e12782589e43090412c4f1f80c2085a747ce8f093103ee07d81929e3b13fc10b4f1b89da0caa78cc4fd072d3c5e2b280dd1c423ac41ce4f158a120d3a789c1b902213c460bf846b1e1f184c2214f0d9cca152e740854a9e1705140c8462d8c9a10e22c2c2fd048238ca2bfc5850c5a15fa784c1cd1e0f19a41864f058d261c12781c0db1c653c06335830c9d2b3a540c94eff81b63b9a77ec66b061a3bee73d84989df31d942c14eef8cd63bba3b5c7070ed53bde0ee84a49deb07742544ef38d461c12778c33506b53bbe1708e12888305fc30983cb08811da63a687689dcf159c7194ebb8ae238ca759c4ff1d8d3ac627e851c9d3f13a41954e9b81fa1a542c14e998cf21c4274bc61308813a3e3148e8d8ede1d1a72bc05d00be0712358c67b0d6138f60d687528d2b1a543b54e238aca0e726e7c4df1dcd24fe68a84df1a3d24be32e879b88e23bb23ccc56704dd1be637c87508f2f189c26c86288da70794369429786020a5a3cac4eb0aa5084e0f482128f270c0c75d47918062373a3c4ce9b1d31125e33184968f0f24bc49f478383c23ac23c0c3131d651dee1898e968eeb14ac74f46e1863e1b823b3c4851d191d3e0da8e3c8e8700ec72b4741863e3a3a33ec0410cf907be0f081ee848b07941224367862e0d9a384c1d71c45126624184988407078c10141ff83c607fa100c1e304010d8e18b8362851f079c147432586260c92194c31306510f4e18c83d286870c541a143d186320f421ebc31907ad110e2428442870712241c147078e121c1a37cc7090df11a563848694835b1d3c0d646ad8e9e1ab2396c74f0e591bee3a787408d271d3c34946a38e9e1a8a005c6fb00151b0e37d86c28d1f1bec347467b8e8619ea346c7430d191cd63a1873480b71d9c02d47658ece1d92395c7670e551c6e3b3871a8daf1d9c36b473b8ef61cea38cc77b0e311dbe3c487868e7f1e2439f46f18f121bc235bc7930d6d19fe3c9867e8e7b1e4c39e47398f261ce2393c7930e4d1bbe3c986ee8dcf1e4c37347618ec21dba375c7610dd51c7e3ba871e8dbb1dd436e46898eea1a2236dc7830db512de3c084b68ceb1e0433a472f8f021cba31ec7970c791d5e3cd863c8eab1e5431e47538f3218f235bc7910c7912de3a984b68d6b1d5c25b46b18eaa12da0d6c6b703591a0635a81ac8cff1ac40d6405b8d02016a005c67f001519ee33d800a8ceb19d40054441890a1102214c4870851) (ReplayFast.packedGroup 6 0x148c2cc831901a212dc015805b098616641f88045001a0c64399872f07aa0f4c211834f01a6049433a834118c232740adc4d90e861b0435e90370d1a1d6c7338ca6824b026c64e833b161d034e24287331ce2185c0c086f70df6034c33a809b18c6110c0c68c5081a7056c1a08c61193a314483f818b01a606b2068c6b90e86422a02dd08b01a20a24015804b008a0fc429e85310a46166418c81e109c2016c7368121024a1ae435f8bc518ae313436684b70ec23a9c12385c30b82157430a86590bae1d5437882fa81a30114025908b00b6049c0908c4e80b70fc4270800d005601142cc85310a7a39b435f87610b82170c32c81e10a460c6435c84b70e5e130c1ea83d3090a108c309834f194231e42ef81e101323a9c33a855d02b603440fd834100b618f2650cc7b194202641a08674a127163c2a984c30a5e14b47508bcea06f026c2939036a12313f41a6468b82921a643454c519ca2399239ac34f18a11b9639a86e49d073a0c847c04500963152741d0831d06422a843c43f16d13a0e01581e1210e3a0c022818d19553a0e0f0874307fa16640908e82a11b14c41b9508b808a319a741c6b90e5e3a0c1ea508983c21d0a843ce590d321afc3a150858a7a0dd2841c045195d399e293907f2102399c2a35081813602ea83fc09b0a4e0d8a83ec6e70dfa0c2a83dcf550cbe3ed418550798d861d0a757ceaf1cc91a7639b869d028d3f2e2fa8fcaa0ef1afc0f744af895e39b2364c201050e1b7436450719d320ca280fc21f03e52f660f982031c561aea14ecbf7184a2f64271803f07e20a725eccbd918492fbe270859b03e60a34363c1190d7107fe5f786b903e612bc255828d0d8e07fa5f7c6c502322fba5eccbf717ba41345ec840117cd2f668268be7186a101483884e3007e41dc0f986b90d9a020c0f18c1104ba1dd45ec901f185941de041821f0442305c1538c069eef07347bb5073839a19a47bb507184a23002837c7790de540ee093903aa0a3138c01f8e6ca09b138c822c03f053940ee2cf83d4981341343a94bfd84ba304214ec29d1cd92fee383877e97e704641464bef83fe12cc146409d813a2fda5f2c6c50401027604e84e318492f8e2d385d297c3010481d4bdb8022007c063470f86521c3c2a34bd5844607ca04ec29f17ce0274612902717aa2f661fd8c3097ab020c01f8221177f07cc14ec6c10e260ca204ecc25053e2efc5f38c1f204e0a7401f8c3f178230c404e81f2979f13948384bbf8106087c5f18083043e2efc60b829d180d2efe041821f007e409c7368c0f177e02762cc83fd02420c6404181e30d721b0435f872f0d361d841e983d51cb2051c2e085c30bb2055c309846b02fe072432c86011c8e1df402886fb035a19d404e8442979b0fe42e04bcb87f60ca25e3c1f117873a042a343278d721ccc1b1408397fa0c0418190511d7e08ec5e18083184a0c9c01f8033178d0c9e19382ab17f50c9e271830106063afc10e81f30d821c4c193830106063afc11d8bd0864f41145ed8301060613fc10d8019001a41cc1934083a0de309418083031d7e08ec27f821b002e013c006821d208a2fdc5f3808302da2f42041c03f09c607cc360868517a2020c03f80eb018d2f0e8378301060613fc10d8017009e003475f821d047641145ea8bcd09be2f0c5f98bc717c20d4c019816d080a418c341832697872f0c5e8816d17cd2f0e26f803f03e61b04342869b17b203ac03f8bc3080a051c08f81211796409c5e74bd989be00fc0f986c10d0a2f440638082979b2fbc5e68c0917ca1384018816d03e61b04342807f01d603c40638bd897ab2f54612507589ca163c2a94bd589be0c0418184ff0436006400b804f001a3afc10e823b208a41cc5ea80c701d62f445ed803320ed2f5626f907517e62fac5e38bd500660d4c0789077864e1a0c040507589be00fc0f986c10e260c9c5e88bdb86a630a2041c08300fe0d4c60580f117b541ce1f8814ea0e3163c28c506f86020c0c75f8239183d41b60068019029d416e01f905aa0d712e42618552a0d3390c0b9506789d6174a832c7110b361d842e0506380a6020a7f7c03b02da08bc7f750619ee607ca82fc0a5049d417604c80baa0b707cc36087130649416629e80b1049d41462749050a0af14ac1b15051a0a22ff282ac99520a70b64577505186020c0c714800d09fe086a827c8ab04f623d2826c48901aa06b2825c2db10e5399e1bb80eb1ccd412633d86c0a08f0a64156504586020c0c821c50900da086a820c017043540fe2988e8aa07b13a4197503b811640e600b80c6a06f1ae436086bd0e661a343ad836301760eb42a350359eea0642819c09b20631b0434680bea05f018c1a7502d813e14ac1b245bf8d7e1d842df502b8b4a174a814c25f0cfd409e1809025827216c414c50238a62154a790c0b51e41408634480baa03f111423e47638ec6160a80ec3bb022d40662cd811f20320a3437281190d361db40a3901b85ca170280cc2db05b23b960a38ee50b81405e29482468d131a2435e50158076051c72781f2a02713f41a750118b3e049c1e9500f8c8a193c308500d9cda1704805c7610d7d40260228e28a00f166c2e04f71876e3dc2711c3bb1c45401630a86b68b5f13141a685aea00707ac0f4826e8b5f0f9421d45ab8b5e16aa800c6150c513e260148ee31f11))) (q (q (ReplayFast.packedGroup 6 0x41a42fe511d82ce0b4a88dc17d035941166808e011a7641146ef5113875e444a88cc1af08b53d167a28384a22f0b9416c8b089cd7055c8868e6b02e944561d4911383aa42aa888c2db0179443e0b083eca21b055c8864efb8cd63bec709510d866a1764215510b8cce126a884c3a32171441e09882aca20b38e40b4510387723bd2880c5db05be1802855c6672156126a87fcf8d02e543f609a81c49ac737b41a98dde99631dcc6b14327807e0c9c0f94c5799621d0c62b4cdd807e00dc66e50fb82ce0b4287cc03f03e52f965f286b8a1ef006404550f58b7a180a092c4f7024943ce1d38079194d43c60d884a8a1df073475450cd821e4334089473f8e7e1bfa730c03720ba0d9634481f2833332b46f283531be5065e7308364832b06540cc8196a1db0e84254416f82aa05ba875c1a10321422e374908aa1d3101482650e7869a038c13650e592ee0b9459a50e395ba0b644c150e18cca3cea51ac069043124f649e82d91469437e4d68335133d43762ed84278cc6109a86dcc671a760d5c6984b5596aa2d344fb90d988e242ca86bc06d042d2efe5df8a4ca1ab319c1138d0e9c8b176c7228fba81030144040507d8cca074c83e50d383a6432a868d0b31369433e2b883bea19b07741df50cb848e0c2a864c00f002e023a863c2c3038942c60e983a32161430e030805f05a53d060ea849a98bb34948618c5c8d9f05547a042018d9e08027adc38d00da0d32394cf5b0e5143166338d3106a634da83ed07d1f9d430e1a98d26a183190c32685cd0c213d2e7a5849a9e77074c79d419b8eee1dfc37387070576066c18550bf83a642c285ec335085542ee0ed83a1216142e60ed90b0a16f1b343ba50b5837e043a859cedf1cf6384a858c66b1ed6384a857c05301011dee09983ee884f109c24d40c18d1a420205ec5db0c01000e06080030179020601980808d07018c848408181021a0c3bd50ad81b609b2855c74b0af71d942bd50a9835e06e408750a7807a10142cd8dcea14b018c1a641498292002405f50a3823e3142766c0311d99399e1d98e66978f13745e34eaf806e3aba7c4d0031f113ff675c8ffc852f134414b4bcb807a2f2a0adc65902b53f7e0e78fde9f4b19747d24fbb83a23eea3c7c6690f1d418627c90608faf073c3eb50a1806e07ca84fc03b03e53cae01c83289c7f136c71f41d983b23caa220c46908814276271909c9e8f058c7a34f5f839a3d7a7abc1cf1ead3ad61898eb48eeb07943ba4e138cd6384a711c0dd1c45427601f8324a13706bc0dc8114a08b138c2009044a13302642948244a12f11141ba4fa38bea3e8a84ac4f909f61952847c4e92011422e2ed82b8a10f02940508e3285bb01f416e8fc8a107193432485b31d9d41e626384bf0a31418e831835706aa3762831cc9f06a2326a2d7c01902c216ba830c52d09ca1352805c23d01213fb6280834c9fa3194c326848f02ca10e47c9c06703892d7e7c988f3074e2d7a7c9c3b1074623aa7a6cf4d07620ebc47a4f4d91e60ecc5c24f4784160b4278acf1501e73d1c07980f719953d1e62480f5190d3c566cb8f13994e03c46704ef985d60bbc10a4ecd84463a9e7f6807e9d4b124406e81c49d07074c0b947d788ce3bb23eac7d50fae1352738c1cd03ae074c4374e678ab2108a72cc56909a939463248e2e9c9f02bc2268374994312347c94c9d83ba0ef408a4c61839a3d8262cc2db05b226da629cedf05021d443838e7498a3166c1464c4f8b4a0fba625c03b1ca207ca5e2c7390eed1d0e0f087431d4a1dd2508ce4f14212efe53883a314c92c3e80581f2942300ec0a34791807e41823c6c3f3210d1e2e2768e488f0716642e0477380a21e421a1c37906851cd60ed866b061e39ec76f470f9e8e0e12386c061011d19ee21f903a8687016427b8342884f3b3430044259fda418a1bfc48b091a11ea1bec427084a0dfc1be8e3c8c7b0ea44c9455d850a1572312cf4d0c49185e01f8bbe8bbf0b3c1688293041a1352132c0d504c91576334855903ae0eb424bc423061d110e3b4858288473be4381436f86421c321a0c53106dd0cfe031834a8633176433282e5061e091e38087790c0107ee29384db0e1d079e0368f1482b7120c23685bd092e3b342fe40d194223f444f7405b835e3c4a02ad08b00b6420c74180d1211e01542cc83f1008a00ac0078e650d721cbc1ea843d06ea399435c873303c2056c65140558056034484184e11d060fc484781e10b320c643a187830d721b0435f872f0d361d841ea83d31cb2170c2e0848502ae062c0c4818d0cb2184c2ec86290f161e3439d86fb0856110c04d867b00aa06b2092c0590401034e28d851d0aca3a82068c04b008a034202dc0450096016c068c12118a9016e741908300b616641f88045009600ac00680d11896314c0f084e101363d8c261852306321cbc25b867507a6108c1a0873481a3422c84184e11d0603440f3859907e200ac3a187830d721b0435f81190e5e1a6c3b0828d07a639642e185c105be062c32c8e4681a3011406880d3211641e484584e1008a0344069805b0986148c2cc83f10056003418c87370ee61ad41e985c1084617e41a7812506820cfc19d874309861ae433a8b29013615a41cb8bcf1949049600684c308460d3c0228c9e81a707840f28c6b0a663162068c04501a2078463340d189b2) (ReplayFast.packedGroup 6 0x246a8dfc45d07c211fa8d5c0d900dd46760188bee996335046f284e3196133e60188cf8a307445c898896185b62582869c66521a543766338cad1c7e326a7b4cd2b1baa36ec71fc4dd20b52d4e02980511ab90c9e6ef8e031bee149c193809f05ff09446b6415b96a6190c17f811301863bd479e815b01d6452426b84c121ba0b5417482391c7e3da44e650dd863a193411f86df00da460a71fc15b2292135c10e82ff02263bac86d81f10d7a190c77a91b916a646541c7875b1c7e45ec7bc865322b23a940e390dd23220ba4332830b0e021c143bc874d017a2c0c76f918b971a11c4503517b875e462a71fcddf1c0637dc7028e3f0c46413470083f108fd2d4e17f811301863cf40ad864d22923bac83c84c11ac645ec16a86df22ca2d4c1728982a2f7056c17f81130c863bac6b189cd2292135c77a80eb21ba0ba411c8f699ed22d542bc8cb1995a32c46a042ff82b60bfc4d6c3b923290bfe17f80c3018a056c1df838d135a19347e984c1229126b60ad83a1135a45ea8c8d18d232e43645de50d184f643645635045848e3f0c8684f6996aa3da40e49044a2f747048c890b9237e091a86ec1f5229126b60ad82ff018603141d085550c9a0b5411f907903d21b7c86e4305860a26b28b2d04505b246aa86ed0dd060a26b488b9130a1bb3adc82991309d6f0b9416d919c8dbf3d1c7ea42ff8742056c07586530aaa193485490b504b24654752824107720e341c481c720c610e400b86df05aa08fc8c182cf05120bfc8c58eb7160f0b945834eb7a32e45dc74a42ff860e26b48c6919716462ef424d817d0c2a1be417f49ad860e0b9412389ad137a25c4241849b0bb245ea36fd14909ae46dc10e864903ea0ba4152802d0dbe3da486e845d22ca470475b51659bc632ac1a98df0a1bb118486e4f6996aa46ac7b490b923193da633080bd0efa3da48c550dda1ba45948e0d0b9231709ec5525165a3220a1c85991652315437612390d1226243748ce51bf976245968b28bbaa37b35bc12e8d60a0c714dc1274d63a0c6358c65351bb82da34028dad1b51c5146e62739148a36f13a48a451b5801e3c8a8d9cef7077d46c62808348a16b06c485a51af81b2058c0375131a26226ea8c9c4b9232546b600d8017001a082c712806ea35709ec53c519d84f6250a898c27b12a1411613d89469fa307340e9892b04f6246a74ac27b15212d264c98b0784f62522123c9b504f625320adcff9234e15940628563043a162c8ac8eeb1ef2056c1a491a920c643941ed8b4913022d3c0e9866516a23aa42ec824687b72cb48ce8b3482b7144c77585650ac23a4405a85630c92193489a9137087244c47f6806d05a6006c00c8fd1047e13540e382d507b611fc0a790451d2a199418587010ef244442ff815b160e16f457c415ba24644a40ad8ae4a35334ec7018ded194e377c26e835320b52b660ab815515b10a5e7a382969fa744d47e95159836245628d3c58b0225469600b824e8dbf1b7c36d868d0d7607cc65f90811a712a5e0f5825893ef2a5c5a649cd93ee09ec4e651a39bee377c6ff878d1c014686599827b1529467e29b8258a33b19ac0ed85d92195466e13d8a9aa33313948a4519793ae09ec50d51958ca619243288643212a45248c9c4bb0ae53a565048b870cd642cc74a846108ba2e028c1c6530c9219443219182a32342e45dc518f8a6a0dca8c6cbb904f62afa54bc27b152d462e13d8bb0a313028c05081c4a30f012c2078330a30b019c1a651839d8a086a7bcc1af1ef116be2b18565022642943268ecf0b5e10e47f481b10229455e0d89156a3030b948b2517f85ca458a70ece1d200145f60a882d2a2f740143a25069a0d218028bcc489200945de0e7817d22161be417b50cf8ace433a8bac64d1e8e39bc0b38fed226210ea7adc5011eb51cae1d183350e56126a8b9c4f90a351cae3958f36a2e3006c1a6516f81aa0e8c78f516d83d208fa8b5c3e30b6545a61168c72a2cf131426585728eef19943bb51658bb2074c33282471d5143ae0e490eb0615458e0a281d308e63aa4875c7010e0a09c435690eaa23f05542ed911ea2c306c421b515f85d2178a8aed0050df9456e16782cd02c6085a845d08b0d0145660df8116a2af06fc08a5155851244fa8a9c3db086d454610d823ea29f0bbc8a6c5cf1fd5452e0f481ed059943ae8758172a29313e428c4e598ada3962735c1d11cd5451e1d38f1e8d431a840b8514599f633f41a98c54a2870bbc2e38feaa21b390c74147778eee44328a0c2e9228105763bc815d0b6a3f1a8a0c205227544fe324864d07b617242d943df87be115a89ec047029d44ee14982cca2730f6c89bc437086605941a6513586420c74219513382ce0b4c72a913183da0c842d884d48bc70a4c16744298082023a0aec5e302ba1924326873b0dd210a23bbc5d90e721ddc3004f9589ba07ca301c1eb03d242b2214c4291f2a0f2414485b28bff180c31585fea25f1764300512d8c2a16f4313510f8872443c219512b9abe09746b65129966e0e8c5b2512788be06dc21d42dd82aa0b7278fc15d1e3d1abe357819098131764604512582ae3cea359c6f10d65448e4bb83a3131142fe30a82f89ef73dec8004f4585ca42fa78fc3350bc63d12774cf1f1dd1448636d86ba9f4b055c0b8415b83aa056c2de86311f4939ae03c8e6aa23f)) (q (ReplayFast.packedGroup 6 0x32bc62a8c790e8709743a1488b84f22a6c8798aae87b70f6c43943278c860c9c484858b0942118425481c702b6243416a80b505d2432c88385db0e0a22ec8e7888a921b190c19389090b16128423084a9038e02d40ad889505aa245c75487050d5a318446c49099212056c16a82e910b609e40e8815b11060a141ed8a809213056c44182d505d2242413d88c91fa20f6a484c8b5114a47041ed4327864e161c8cc488d921a242445845af911a16ba486c27912192236142888c921b0a1455b45af8b5e2432484c27b121123a613c894c91cf09e455f48e384f22542446c2791579220e4418c4304f22b0a441cc431225216e42d828504f621c243bc5d91185216e4418279129d1f566b1885b10ed16be13d88b2864f08f427c815b043a0c9c289858b0aca16ba333cc6706aa34da2d7c6c91c920d346b1885b11b90f6e2ed90ca864f08f427c815b043a46548db8519078e135c193866706ee0f6a193c239047a08742d7837722f6358c86d838f064d194609784168b5f1f542bc85ae860f004c01080c6817b02f432486530ca2193472d830690cf330c12e8cc4909f329c8dd8dca860f02f40ad830710ce162c42780f31e25219e18380bd0aca46c40ad821d0b16213c775885ba1ba03dc8d4484f91ce223447182e521b223a23eacddf1c0638fc69d4307817a15948d88561060e162c28991b51ac51df614985b2860f02f42b291b1060d1cae69d912b1ada37dc68087431c090c1e2c58eeb1ac502f605e83070ca619243288643212a46548cc825920b2418c00b80a9239502f68cc80bc8d93003481c40bda36e02f22d7ccad01ee32c205ed14902b616bc4e681c9017a199c172919a8b5f056c8ca83772292135c18385ae8ccf239413c8a98817b27dc4e68b5503ea2d5c33382e915e602f43be874d1dda126c23883b511d116be10e83db9ac6436c1c78f4d064d0c1e0ad83c68343243c48b84711129056e0d08ff902b5091e324864d224d056e0ad8085034215947f685610ac6091c183858b0a2625bc42d8ded07b626044ce833513550f6e12381a10aca0c1c2c5885b0b5e43940ad81a10aca158c2b080851fda091c18383db0b16144c4b781db0c9a216c331849b0e8a1bbc2d782d51bda15d4075821d0aaa08ec1668d5f0526016427b86c904ba213c39587d490b7448c4c8484f934224947aa896a87b72654183c15b0342091c1838b4f05ca1594289864d010e0f6c426884f1d9e0ba442d86de87b70f6c2d7c2e91b950f6e2d7912921b227b2183cb8702b606842b285630ac2091c5a7851312de19341ed82d52296021c2aa81d5060e3b3c14b885b8186455c2f143079036216c4208867060e1caa5a7c58b03410f6e04285651fda162c289900907b608f476a8b4e92df0ba48ba43dba01215842b18565047a45d476a83da848f06844b7858b0c92194c328864d1cb6091c10e8995137224740be8e4705b6257a723c5650aea198c0ed91231f8612643a386a7032602d412c854d1c0634ec6fb8aff8a4e2f1a48ec2db123926e616d895492df068412389950aca155457f892912be267433281cd0bb612244dc910722ba25ba57fc1a1048e159489190b8848f068432486530ca2193472d824695e7276c86c8ae08b5f44a41d190d913f9091e12382e502b606842d7831b010a15947f6821d0b1608f47b445af82b606842d7824695b300dc7ca45af9ef6074c3328a970aca021c038858b0a263cb472385af02aa2b6457f90b115e53dee0848eeb047a15940428fed043a3da676a8f68848f056c12381a0905f0b644174247a0a6091c56f8b4f02aa19ac796c0711e75091e04285651fda091c086823d211e3b52123cf2d0b16455c12382589e5b02142b28fed021208f47758ed5166918b6713862c9dab372c650cdbb06a2370a583c52d0aa526c62388f7a834346640d049ad8ca6194409890fc848f194c3289063048e3b520d0c1a103ba328412c906301ae26b408a47d78cd20c2a182c2cf046e0b4a123c0ad20c50686650815b010a192412c824120c6416406b80ad1fae2c1c0d091950ada0c141cc834f0cca3cb41728247125625c44d889bd02fa185417e86f90fad0c168c186530ca215541d0810d038a059c18241a182b632845838fd704b2418c05680d700e2193482290d1022a071c87081a7034206a40aa91c505d244c45908bbb220e18548b2cf870df944c65c690d9140d434603886530ca204340e2815121c12c1e8688b071fad43460ad9149047a07d27ebcca104b209048c6919703b643448988b23177a0c1c7eb5131a31a328412c824121a20b540ed919720c602b406b9059226204540d8866705aa056c038864d04764654168839922ca0ccc1d78f4b9e960d6a898c15b231a199c89880710ca619441d0810d093607143a4815104e205c409e91b9055a0a248bb8b16a1a346348cb90d12321474601f803b19f5473e3568c60a39b07b409a8e14a3970d3c1cc4ca199424652883c665061532862b4856d02b6040408481070186021432986510c9a452411e90792372130470a81331c72441c6508e8b073210dc1a74fab9f562e3a8e4c12f029d056e0ad91c9022616248cc42b782aa0ada8e4c25702b52d5e5ab90d913f12ace13d8ab2a38f09ec55451bfa37e117a8e2cb0b13c6436458151c381ba0e62865c6652195470613d81d3039a) (ReplayFast.packedGroup 6 0x3c1a3d2d1c90b65177e174914b0bbd1e8e0d881bf02211e8614f804c8f3f092406182588e77076c0e981cd12511abe30a817d0c531abc314472d93ca0b6449646f984d608fa373cf570df23d5236cc0ef08f51ade62c8b048ac725cc16c8ad08707060c8df41a185b22c320aec7b711ed056e64c80f119b103b61a98cda817b02f40768279129103b60ad80bd10de221c738888501da05742b2887b09121964438879f0f42158c2b085550c9a144c17484d50bc645d443a815110fa05f430a8c0882bb056c076856510f6122444286590aaa21cc4d585db220e1bf48028874817b02f40ae8279139d05760ad888f017b0e0c3e281a101da02f435b81c905ca09e48bf8ea90e021bf437f876f1012201437786590a26190c2c5815d1eaa090412c8541119240020aec5630ac213543bc873b0aca193454491391516241c0ae829314ed1ade28981c90aca158c2b0864d05ca09e440e881f1562135424480cf220e1c14549817d035a05440aa915f0f750e0e0ad80ed0f8a0e0c1d085130db207240d085630ac202f4321864d05ca3aa437e86e709121adc3d287a309aa1cb4174882e8e5b07241728ea90dfa1bbc8bf865902b6155439687a911751cb60e488008dcf07241728ea90dfa1bbc38087790e7619642b288ad0f5e1ec446886e71fce22fc14482e91cde241c47d46d982b623e21c1c7c501da056c3de87bf05ca03b4289815b01da087405e81c90d6e122432c85630ac215d42aa864d1d521c0438286fd0e761de439686ef07061e8c3d284d50db21e9c17482930bc639bc48381512236234a3d3c6ef22fe19640e485550f4e1b9c3d4d0051fce23042ec8289227e230a3d3c80111751b6614388a70db242dc7aa47a58b0e2a5a3d1c1c90f4a1ea40be86150dce1f1c3d346b7891219640e4855501aa1e943d188a705ca45fc7548ecf0c2a22bc37e86b70dde17647f3915511611efe0e485650c9a22b41728ea90dfa1bbc2c588d102fa18543738f55117e097c1748c1d1f0d1ef60e485650c9a1ef43df88b912060b9406a8489220e1bf446d817d0a2619fc767815102aa457c46647c58f6e1f52316c0590405068631687c511d218b43e2881501da15940d0864d03a2239c172827913a62a34556817d0c2a122475487050dfa06b40aa8a7f0f8f0ba47c347c581da068431685650aea198c0ed8819128609e448d87c50f8e25144a584710eb20eac24c4819834203b4316856505ca09e444090d910322742440cab110330eac7a2481584f22b023ddc279150918b60d080ed0aca056c2aa864d0c5a220445989111122235447f8e7105ca231c0be86150912035475482e922c918b60d080ed0aca056c326866303b618b4437887110ea221c43d80d50c2a05f4238848311164362316c8f905ca436444743dba0b209620d0c0ed0aca15d40ad88e3034218b41ed88150f763d5a40ac279103220543ac8a908343056c47180ed0aca193445b890101aa236448b8615112a05f433581a103b6120c4b7888b9dda0b544d58f870e89220e0e98800903712f458340ed82b6216c445895102b6220c05e828501da206a3dcc4731e151e6e32c879a81db0ba40e887b90c9a0b9413c89d5151e45fc55a8ea90dfa1bbc7f389a1051204f473782cf111a054424380ec9117056c42d8951121a056c0e988830cca0ba44458893116a235c1728ea91f6a05f430a85550c9a3f9c7aa828904be39bc167888d02a2121c2ec8e3c9117056c44549a18c9a0ba48a58fe71eaa0a2412082cd055a096410685d10b9214b426a46e78dce1bbc7e7825d1ea925ae70e8f5492a3056c42d81d311061eac400c5db05be432a3d5c8010f55250e13c8952918f199447f8911118e23540e984890bb6401437e9106920f3f747e383c90b6a420a473c0cf019a2ab2471c8e7121d232623084a0911709ec4554817850a205a40dc2791589205e13c8ab4901b241c13d88ae9017076c24d4801850a25aa3e4c9ad00511eee1d58b628f6f09e4554462d84f2275a1edc279158d04e609c83ec864f2d7c46e40bd817a0c9c32687bb0a26162c2b283db0c5a452c40b888b1d9e20043db82790f92202c40682e51cd51dde2ed82db21950f6e3dd858b0a2602f4193815b0faa1ddc3d0879f1d9e39c444589ab07b51dde3dd87d50aca162c28980bd064e13e40ad864d1036452c40b888b1d9e0b943bb488b8c861934417d0f10bc5206e3648be122a11f560ad88f6817b0c9c27c815b043a19343168f4710361eec2c385130b16159440b834d017a39243ea47bb82b61eec44182e510b5206e020808a902f13e428985610aca45d23ddc32709f226840fa85188f572544464462d864e13e40ad821d0f7615d42c3858b139a206c31682e505b609e44a1462d8aca155447188170f56222c4178e630082429431649cd82b613e419387bb134226ae4d582e5209526ae44282d9119526862c38575064e087440dcdd51a562f1c29385291b8e41646b447bb9106216c28c81f51d6e445a3dbc27910351eae13c8f9f15062a6c557914715711dde3db87b10f761eac3bb87a0902f09e440b499d8d920d324b7c1a12166243a400c279100125ae13c8a8092a309ec4524925868e01ba48ac279154d243645c827b122924261a98df4864f242419385610aca3a442c58239047a094415282a70e5603dc6398c671946)))) (q (q (q (ReplayFast.packedGroup 6 0x3bd4254905b036a41a42b285a91c5e0e745b9884b085a0d147438654a10712145975069891212145ae505b965e23c41d98b7ea0af0e840d984a90ce2121482b8b2f091212141d98b5d01ba23c282bc48516fd414e8048112a097120c824c48516f93e161cb83990c923e127c8c45708b219247c8504586be0caa81bd0371cc92cfe59f85bd1681091e1238396a073186430d84d4a03f1594717500da38e2e2a7eec2e50c72067c0d4862f20d13f5e06e839c9fa3012c1984fcf890e120c5ba4fc7a292146427e839c815f02bc1ba4faf8c9a0e3c21d4f9f910e20fa74cc4fb0bda135272ecb650b7a2d8a5cbc489090e120c5cb8b9317f319bc250452b88062fa226bc489090a027c295836686bf13a46138bf918820d7c26b803f1cba0c921b0c489090a0d8272ec7150d8641421e8c0a700510d7e61384d706ae0d4474c8bd318562fe4341803f07a230cc1af83291cba0fc45f4804323910d7e25c8bbf00c62f0426084bf090a1204241870b0e2a1ccc361835f185e0e448448be9008604bc01480af06d607145be81dd01150f46242848707f216641e887809d33139461e43d19d320f427c7c0a1014e38ba1afc489090a149c1af436181360d827bec12f00513dee33884a09ee7167c1464efb89c6407a1d5c3871e09076623881d8823b076c77d411b823a046c08f908a864f0c9c59883ab16513dae18085eb0ca93da62ea864d057607dc1394f318a9e3cc25a7c27f0cd22d3a79fc0b121093cb62b3859509fa38fc75d8e370a6602c479683749e6f3bfc06d8f1301262b742848f051c6e02c429e83751e5a262c79b867116d53cde3368b6f05ca2dc486c89fe9e5b123c2b383031c4228dc2d58ded0b5217b430c85b2885f10bc7524f138776036c0498f0580da3c12785c5110a161352622cc4504353c16284834c9de717c421c4ecd898612ec28e4eb789c2403274dc17d1f1e3d5273dd0c7012539362a68e4d06e516a62d685a90ca939d62f686550b5a10ea735c4ed1c51399e846854d1c9b037c7194e47843e049271fd09109fa461403680929c3b13fc10c4e1792ee237403b8a449bdb168c2d08654998b08e476846e58b36049c62886e507a50be67da82f8984719b433b4c1f9846307c0e24b559dfe19c41de8f7d16a932c62728518993b179c2f284d48d2b0ecc33487090d2a3fea0d3c30f034e1c041388c4e92c7075c16c89631f7531660eb8c5898db4204726907e98b33c1407e4c4f83a23eba621cef30fa9307651e82811629302631b858297b300841ba4bbf885e01ac1a74b578bd210e25aac0db19392d3e2ad80cd13ad205e25c84bd226e443c1f680190699203640b880c961b141432a4af39582147a484cde7121232ba56ec1e704e615c48d84ad58cde1292568d00300523b8c0308272811b004c00d808c958b10846278418861b075c1864ac383ae19a4733830c958308fc27f8518957b131428c4ab9899245c255bc4c523092ad6046805d00c60e72033c34f00ce38ba558c06301192abe16c8bd8955b0a042ac83a50b05110e33083af08852a6e33287b783b61eda54cc66f09512a4e27183fb0242405238ec0f10e3a01fa548c4fd0a352a360f0822300a241240f74a8b845a2b62544c1b301252a0e2768552919b0c74466495f85c20b5c4af48758a8221d2540c5ed22a5178e2f785e294d317bc8a04a4f8abe3cda4fbc5f521f5279628490d686fb12241be449189ca424a069c49101a5275e1d98e9a93a70e347f649a785c20b8c4d349cd850209ec51149a19ab2088469848cd8a021352350c8cd05c62682253c1dd094d07560ea86a093430b844ca497380220064047496f9b1a365c1a88d9292a313e4274851a929711240c3423384661b2c380492d925a385c1d18b609287004c00d808e927f018c7f6492d9c2e2e12494c277154d24762769008842f018410b4911836e116a486c0af08a6061a417c82f13d923a64748bbe920f09dc1408ab48b131624089490381b6043a281c503042923fe52782e5126516062c087d491f724d416c8a2c91d3296c1d48a528223036c08848e780fa05d218cc1d306311f163e28b328b031dac2c048e3813e415a46dc4e10ee523561ff8dce91a7289413d8a688e3b1c740f748d1a0a2138c01f8f72919b24d41728a5e919308bc63648c7a0a23cfc84e42178a06085a461c93f09c2138c6c848c19b1a22fe6d2840519e9102e023840b239122ee3b085c38b32170a45cc3f903f522ce20281fa9163321c6a788ad84463462453cd931b1a0d4c64348819102365a44ac0511d99224664a8d2b0446355a445c835110f21341d78850910b0e945294881990e0d5c6c6487d99d605b469547c999f605b46dd45b183da1f2209cc5b1027121ee2718e6090eb136c74e48739af235ec1a98c8090e30b944c8486f92420b644ed44238cd2108c784482f940e0e944fe481f88ce2da240cc1cd0eed1cb640c872c903b1764865481985ca2472221c443221520563268501226e46c235bcc590d6e2026172895e90032b3c16c89708fab19a418747cb9b1a34643e3c4e320b51f161d48b288f7f0b6c17289588b0319a42c047bd95ba0ea456a478d9b4236346ca878d1b3105c60e981708f772c0c16c89b48f6f3dac73a47b1825a053a3d7c2e505b61f2a3d4c1db0cd6126c73d8f008afb19a42be87a78ed6) (ReplayFast.packedGroup 6 0x39645e9836b207213541b48e2f0386135c32a435f8b5e412a1a2c483068a16bc82443458e6216bc1a3808d09060e841af8f911f0a16941ec842d10be0e4c1a28e2e872702342b484e711990d7e39885af068e120c1af81b907260d14323845b07b22daa1afc3690e6216bc046848307420d7c41e85a3109a0c7c04684e709a920f6240808d0e62210c1d0835f06d20c7c2d783470906211426a84ef107a2daa422c5af068e120c00984c110be38a441e48438b4a116c0db81bb1f5e37b241ec731011a12041ec845b036e06ec7d78ded0caa17a420c813d09ce1cc41d0835f06d20c7c2d7848309aa21b47ee87d88f6740e426a836908b91cc67e785af9e6a16bc398847516e51cc6243834716ce16be79a85af0e6211d484147318b5e0d1c59545af874212a40d9835f036a16bc79a8347011a12041d987310f6621144218b6d0aca139c72e47b39e6a16bc3988347090a2da2398c08d090a18bc1d0840908ea39547a7898f1702391457445af9e6a023424283a10b5e102420884751caa3bd4462887f11c20b64728900b184116be1a3808d090a12041d084a91dea06c40d981b5120a139c3d94347868e0fc4046884b011a16d431a81a5033e18bc24385af13e625f41f18b4a8b5f42142d7439589fa40ba1a3c39520960d1c0d990ec872b0d1c0d983a109520d1c0e18481011a0e546f6848307420d1426b8397063e21343da836a8bf70c3c5fd85fa89af191c2168390868b070c0df84810742195426b831d068a0234241884d09ce40e238fcf4d1661135e21d8451072d0e561a381bf0c9a0e5421c43e388e63e2c3dc436189ce174a1afc56d068a0e721a3c08d090a121c1d0835f07c60d1c2cb85a70b4a41a41c78c2f1866306c09383d70e621c7c26b8361180609445ef43478c9a44d42b483f1011a443c1a3883d09de0cc400988cc907b023441e84e71cb10f8e1af808d09020e84717839d0a560d141f18541090a0e848258ef51c82416a41ec48509060e84009883d10d2394477a808a909713bc19543e3863e023461e84eb0a622f621afc3f107c61ed4195835e8a5737b42d2884a86bf0e841ce8347068a38bc1b4831f011a1204241852b06be135472e884b8b42070421b435f8906004c1af884d106a3fe40458e508a570c7c2d2844509aa128442643e38f6a02341d0852b0b4a193489a85690ada0f8c26a47b589ce0232295c64d20d210dc1c7843087c71594241835f8742213442888351dea0ecc3d6408d874231041af884b011a223459f84a1095211d40d881b318561ed4295832b1c5e0e64326856d0ad20c7421b908b07c6394441a84d48f6b30ac04683a1167e12a40da81b30362212c2508475111a0d7c240884510863fca3d9c7b50f663fce5e98e5d0c9a39641f184369cbb40e432a8e2f0bda0da426a4c2b811a212c1d08b3f094211d42448b59011a223462084891cba17a47f582d5091226245b2916313f92cfe1d0884b011a22343208f75185619bc62084891fe62d6459f90458b5e1a0c7284ff38742212c046888d0c8241147bac47501de30de0d884a298570e841af884b111a190489a8bd3011a2fa6338866f0a312f4e26284c9068a0daa446c08d090e2fa4446866f16f12236244848716b6023442583a1094211d42438b67011a0e8425481b31096128423a8ef506be31042438c2b06562f4c71b8e2f0aca22340d2819f090e28044c68f5f1eea1ee25f4cc4117d216f4615c48716f514ae2958bd297d30234425848707422fa423a84a1094619c40ee88ef16ee0ecc5964be9890e2d9a295c3f10662012c2958c37088a2fa41fe8c32984f060c0144bd3984e0fe41ff8c33088a30da046c35f0912120c0468b3d1fe616bc8048c2b06aa2f4a849c3e321253fce27e8ff2a12717b489b4ff3890612240468b3d06be0d348528ff2811b120c0468b3086d739641cb839d06d206fc77984d4811b0dac4258fcf07b20d7c046832b0b5f309c1a88c2a811b0dac4258fcf07c60c841af8483068a02341b4884d09a902367e7836b10960f641af832b074238dc7e7834506d610b4425832106be12045e08c2706ae2f4c8458e2f01ba16bc046851d047a08ec4fb9092811b19b428b8655011a40e22d7c4830b5e304a845c6430aca45cc8a4823d0c21421627e902f1ca10dae1b58fce9fe700347148e51984e0d5c5e94431836e06fc728845e86d7212c1d0906906d61934324838f1fe610da1b5c3a120d20d1418e884b06be120c1b5884d20710dae1d09069210a10c442581bf1c5e0dac0b08347068a0c7472a8483211600a45988481038219541af83a1212619b428d8f3d1e99424e0cf848315d61ddc5c3508b89062132842c3a120d2212c21b8647072238bc1d0906906be10dc42583690bd20c7472a84831d3221b4415819f0eed0e460dc839108bd41a621a8433037e19341ce5057890a120c2448b9b0aca4522722c2df1c89212e825884b16e712142438b729e9f2a642f4916096bb3d3c185484ba0ae0e844258437036212a43388643153206fc5ae50578742190432684a90366415c7179068a0af212c1d08641095206c421a831d1dea17c42f6864d06be12145ec85310b2a416a743cf7506152f665ec84d49097412c82b884b0c8619bc3388b5d86be122424283a10a3213f41ce8b5c9097412c82b83a106420d7c2428481090e)) (q (ReplayFast.packedGroup 6 0x1e27a8c0117ba2fdc04c80390a520c4c61f84db1782020c0e081c3036a06ec7b186cd202e426417982f504ba09841318e651e1a1b0435e868d0e261d6c05f80bb064a151c15381cb0cb6275c60f82b1000d13d62798be7023e09445ee8039062630fc13ec25117ba0c0c82c8c2d010607040e181b503760a9c5fb8c1f18220884158827d03fd13ce18982ab187d0c4e26d83130106078c5e0830310be0fe461890271832166c5fb803f10d2300482c8251185a2f74293809b0b8a399478686b90d82187c3108733096e1a3483f84f709ea13cc05d80cf0e1d21a65fb803f10be10145f383f91862409c60c84db010614a473686b90d9a04644348c5100122ff41224869810607040e181b503760ac41528c1e83fb04640f1859b023e12dc33a81fd18a1217e8268bf6908b3ed417b448f891e3db2421c4c5097a1472369c5ab0531178625e85528bbb1bbc238861502fa3d5480290010f2e3f7c2ee85e10da50f862cc81211dc9060e0c183e108b120fe2088f52833b445c4dd40ff80863df207cc0f9033a03fa41ec6610e021c0c3bc87651812180231ec9910c7a2622415cd3f0806350a3dac65f02fe11ac7bb47a39e1205f47db47538c620bea398c0db215a38cc0e2856f14691c7e110822319011bd64648d468b8b13742e246d7824e3dca31dc53106e912c613b84b08c6b09ec576462f874a156478f46258a1e145426a460ba20a07122fec9cd125229722fdc4c9098214622e5c5b5152d171601b9036890b12146ec45b5899e13042a945af898612ec28c459d860619c42b386548a570c040af90fd096717ac167420385220b2a091c4e91d61015e3328157221a44ba003c03703de1ae4366909904c214a426e86bd0eb6046436286c303c6398473c81cb0cb6048c101800700ae14ac35a4123896613d41468753024606b2295c59d1c7913be1c3868289af13745e18ad881830304360427d8a4e2b6401b8bc70d8209f406044b185ae07e46a344ab93fe2dc42388b6a83cb079404c867487c709741f144a189c22c3c2e144859bea0fe46f744818b320f52218c4ed20450f8e04c839287a3089c4564393872612b42558201840209121c9c1f307221ae425886cd04890e465f281f286d727940738f04868f11c40e78fa084cf197c53042478b96171426a41a5860615bc32a419f854239ba046c4fd0691016e02d808d074206940cf824709de128c25081af0cde0e442d2840d0ba5091e0d2808d00b6067c23a884a833f0694046819f0353104442541a5835212242428247034a2cea0cfc489035212141d0805b011a16d431a819f0c5e128c25081dd133619bc33888fd173e2e745d0828505ca099c18741a58f6a0e8402d82470352023431a8489034a067c3178487068e13141b589ef035202342da8635091206940cf862f07260f6459c8b4107c625e21c9c3a100b606a404685b50c6a12240d2819f0c5e121c5cc899907c62e4423a84a1172e19c417283931729099e1338624868f0e8402d81a9011a18d424481a5033e18bc24383d10b4616942188a0d090211d41a3448197322e442da8480886306a484943d18742121c317819f034a122431a808d0352016c1b583d107b22d6a1e8c62f033e06942448635011a06a42da843107a112061f1899888632d944c483e316b10f460d4848913f90dae1b581af0b6a0e4423a85d31e9e2e445cc899907c628321c8c45b0c7e12821b5c4a3153211d42e94345830a309a0d5c04107a1016e241848903522cf412381ab090606a42448b3d0f6a121c5c98485173602341d083d908222d7c8048e490f46016c7cd80ee848f06a482241ab909602320d4c7b5035219041c8913507420dac0d582470c86120c5e983451f3e13541b48e2f01ba1c7a1a2c3a1035219041c8913503562f4c1b582470c8618fc046819f090619b421883d91efe0d141b484d510da1ddc41544318cda174a1c8cfcf06d706a4338848706d60e445bb8b7b011a16d431a819f0c5e121c4c682e50727099c312910687230dac0d4866f090e2de21b5c08d048e06a433783a1035619047ba84d6835706a4320808d090a0e840d585f907260b5421886710a562dcc240839106d639444fb823b0a3d14ae0d585f9048e023426bc7b50ba51206172897e8863120c24281ab07260b944d7439383560e4c3bf8707033e441a1c9c08d0b6a18e431785fc872310342088c37086d099e04685b50c72067c31785790bf506ae0d4904b07220b541c9863b0c6a12140d281ab0cde19c45db89b305b20b845808a6f1cde27dc14481f7040a2c7c55d82fb04f61bd436b8266872712142438483175a19bc5d74391872206a4046848509062ed43058c20872306a4242866f17010e3e0ee84a286d70b9416d895c848f06a412386710cde0d7e25e8abc848f120c824835f035218fc04685a5048e116c0db8641090e120c21b8b7486bf06a41d0863f011a1694123834788b606bc2514247811a17241234345872e0e447174247835212f42628be908fd06a604683a1068e16bc39881a90b4a16841238345086210da1a2c08d097a12142408483174a171482b852a848f02340d485a50e6212041d0852b071e41a20d4c7b507421cc41af8247068a16bc1a3808d090206a4317848306d6217c2088f7f105620fc72880710fb20b6479d424786420c7c18e824686d7) (ReplayFast.packedGroup 6 0x17046fa412586360c7486284e3079e1f34157801d098e0c846548c8b0b3e049410c821d047207cc64a82db05b21afc549876118aa0aac5e68cae824b0c846548127063e328c18e8c9f03c20f342668311147e31cc0f980590d7219d4362809f0136049463c8c4904b6417a3e6c2af004e134414c4425879a0c7464f8d5d044e0c7c6f5831b1ac612fc26383d10a3641e4177823e87a315d42c78aff1be50f3e019803f18cd0f3668c8c8706360c7445383d1043a36340198d9300a60c846cc84e30f9a360c7f78cf5084a0abc7e5883b079a36941fc861e879b0c6c6c684e30642366430f81f305460f341e786b917e635da212c82105b210923e6c31b1b1a138c643831d114e0f4410e8d9300a60c846cc82d505de0ba467c861f108220843e683f907f619940eb911e87a3007425f84c70fe234641e8822f1a9e360c10c82eb1da128fe86a821f22d1272627181f293670c6c18f83211bba0fe46fc49af8c8e18fc308462d89ee18b249fc31b0642238e7608de71a120fec7054863858a0862422c0b51ec11fa630a89988fcb1f94239847110c51f963f2846d0fd11bce2b8831d063e039c1cf46d98bd244d21b5ce071bc60fe4707433f8aca0e5a17cc0e71c6107fe4d98a5a817f238c36c80bf05f221141b58ee704960cfc49f90c91e0a1bcc03180911e262d542c089bb011e10a40918ed10c7e010c84d837509ce116c1ec89af095607fc5c448e385f202fc47189c8943b09fc47649c98db202fc17c884506d624fc78286f31c5e3b4427389c9012127a613f88f2939324fc19f86f3024626ec338863f1dce092c8648063011e10a4021909b06ea116c1ec89af1e6e11b42398a04935f383c6828de321d234fa36cc0bf05f2211470f89af067e059c0488b550db1238e7898090908b02fc7cb86828def3d547da90ee867f079c7cb833e8de7024433680db1e263cb456e435988aa061a17cc0911522139405f86831d763e5c75984fd205e147c1758e6f05120904038833309020d64140873b05f21cec4da8bbb1642285c170907a85f30be459289bd143a05f44228eee85f31bcc49589e91dde185417c46f38cba11c477687450ea21bbc3838f551dde25c21acc73b06b229c44e48a75148211c437b874d1dbd0d661ac84f314a2270451d88e30af245da1acc93b149628fc53989c71eaa05f437986f70e321ab41ad83590f7215e4506d04d1a8124a64948a5c93e73e5c7f6827288a3195422889ee8db31b6423f40bf817e02424f7c5a907d9273613c8a2092bb257444d49bb8b2a13f476949b39386436453049af8a0a17d481743a98752291a4cdcddf1c0a101468047298e52293a4bfc0dd0776045205fc97f00c613f47668ed3017d0b7654a8a7b05ba252205fc0bf011d266623881cf1d1d25fe4bf85fc931f14142f4902e92ff25fc1dd868292ff25fc2fe493f8aca24fa4bfc66d00c60c7427e8683205e03742b28e410b0214c433684291286455c08a8f0b09ea06d42d6848e92fb018c214497983ba2a62296c52d0a5e19524b5c15505be3f224aec279144524a6142889a922b17d48994905942a2e9c86c8baa905720ac67548fd8a5a14cc78148e38cba11c44b548e184d60962464c28104fe23d2462c16109e922be2d283ec8d3b038434e48ad83ba0452446cf970a9921fe48a88f490d309dc13f88ae87c7132c1f1485f84fe09dc455483f81ba035c1b947919aae09746b4428f8b360a3a387c7c71a551a761b68e2e8c43238c39187748c3f138c3c845c581b609ca2c0c0dd0aca0eec71744f58bd210da279c3af1eba442a250cf71076e06cc71785311c8112063379102881f17d488e43e384961e4a192c53908960dd2189c51119390bd610c8ebf00ca38ca179c04300c208ec047427d8d3a1202131c1211d5d098622283ec848b081413941ff94162c6476e899683fb0b6413d8580817f003c0208f2280930b647b74045847a372a003c1bb008a3064813864b000e116c61a81b50c8a129461880830382070c32782a1053e0a6c5fb8c3f17ce307c30884e100760fd4090822109424054625846b08e20b945da4007808a30648138c31010607040e181b50376001c61f8599053e0a6c5fb8be7183e138401d83fd024208840f990150d7e1d8480d4007808a30640038c250602169c14c8011107d01165fb8083036a06ec0e081c3008a0a9460f822105620aac61f84e1000e309402581f10d72046462881271862103c8e4404580922f745f38bf70076001c612808303fa01145e88051044607bc35c81ff1876137405f41ff8106094c60083e3182107f60038c251cd601245ee8bf717ce00ec61d8e6509ba1ae405fc259023e020c181905904fa30b461f83170a4e026c0fe404997ee2f9c01d8007184a020c0e181b504a201246008257182230ec10f825d1f2a14a435c86cd0d8a1dd41228125185a02546148e35018e423c08b400797ee001c61d803f04c202fc60c82ab17ce047c1298c01010607040e181b50376304410f825d03fe0ac41538c1e84c32fdc13080bf183230fc01f84e3000e30ec04181c1038606d40dd8253180239b435c8119209a10145f382a5183e0ac41108c51182200141f14261800e30ec12b8bdc817f409c61882a1187e0fe48264007862630fc0038c19204e0a8c5fb8c3117ce0fec8264007800e02d419184f30539))) (q (q (ReplayFast.packedGroup 6 0xc040b385f5060a3a948e680a3022912fe0e7879a870b0cd43938739070a18dc85e436386c63f8a257c88d2159126e27f823b1d8d125e06e901c890b44bc5e28ff0887f299c4e290d914d910964648928882b05b464343f78cd2125a1ebc4e50aa50f3e2af916e879b19ac3db43cb8cd6156c24d876903f50d9e38f86f486c71a44384435d8bd60b4219cd0011d1a3b7a19bc15505be3e347dd432181b6091218fc241051242fa18ec2771d950c6e17190d885070a0c4eb431185ca43ba17fcd130f8e35e2179c3bf078e0a8e06e839e83f719a413d858283c340d418641bd837a1952092c03f09c641c433d409f813e08ac1128d0e813f34641108d4e8117138c87c40278bd60b32011c2b10dae1b8c715862c803b22ec3ae40159ce6355a005c125003a005441c800b0046009c1e6808b024a0c7411e8dc319aa0d4473b40278046049400e8015004e1ad46954027801600e40118125003a005418f808b011e03ac10e823d139203046e340238016049400e8015063a022c04780eb043a027c0118d3709c600fc4e486c10d1a1c4c013908119bd009e190831d1bde009c19483f107f644f467e4023824a005441c801d011e08ec10e800b06a207840118d9719c2357c69d805909ee138c01f839104ba0bfa0f0c83900160d4404f8125002a0074047823b011603ac01c81e10136365c6af8d3b01761a2477d409f863e027c6ca4023824a007400a808b0212023c11d821d0016008c2668ccb197e330c271803f00b213dc1c8825b049e219a0f0c125002a0074047823b043a022c075800b099a0c8401c809b01761a1c347868d0d8a1c5436089c91a7a343c2128bcb0c5a3cac67582b107f20a8a04fc00b063e34e4271803f045607cc3608713065226cc1e782ab1bf9002e00581fb07e2009c00a814e80170c6c69881e10642378418f8ddd063a376441c831123a233ec09082f31bca027c19b800b095a12d473686b90e5e0fdc33a433789a207ec1f8893f06360bcc6f290670db20c846f083cb1091002e0f0833706720cd400586750e6e1ae41ae433783c20d9c19b87250e420cf4361867906bb12bc1eb409f86360c7c04f8ddc866f002c392836685e707ec49f83f109a212fc2e9883906360c7c6ee83211bc234c40fd91d1127e0c4436c82f3087e167c1508dac85e70c6c18e8dd9024a0cdc19d84f710b23564379848483f70c6c2638de703f60a24698836310720494268835d09ba37943ad841505e6419c6ac82a90c0a36ec16682b110511d6e18d81e1024a007400a91d119f61d6c35c8fff043a023a3adc32106363784093859f063e377418e8dd906221cbc1e9833d0cea027e04f809b1ad6095466d435d86420c6c6f081fb024e167c69881e1063e377418e8dd910720c443ad91d11cda1ae4397903b07a60cec19e835d096d1d6e18d84c70556379a263c321063637840fd8d31063e377418e8dd91072049418884e1098e33ec3ad8dbb0f0607c417989a08f070c8418d8de1024a1ae408c86d705620bcc6ac475b824a007400a86b5847a023a30bc1e10c2d07ee18d831110720c746ec831f1bba0c846f08d311b5a0a846f384c703f5185e01b809b1ec9131e2cc84e103c200ec84481210d721b0c39783d307aa0cec19e86b506bb0d7433a443f83c213742938fdb1cd90fde19e83d686c7005400e812506c6022a1bcc4e30c2d0d8e1bc8839024a133418d831d063e0c8407583f71a6234e469b8ec906a234ec0848cbf0072026c05d86870d1e1ccc38a83631e550fde1bc831b063e0c842638ddd1bc210fc1fb875b082e0aac20c475b863e0c8442e8f9908ae21940d7863f094a1f921fbc321063637841fa83f71bce0aac67d44c7824a005400e808f043a009c19084e3007e07cc360871306520fc41f98401029e340a1bcc839024a0c6c18e831f1a7e378c6f88dfb007e0d44700837901d60424671809b01761a34360905086f3049400e801501150d8e256809b06c60de42128d3a890b08ec77042a39a460a8c6a1442589b641d46a043cf863e0c846fc83fb19fd0f36092801d002a023a092c839024a0c6c18e83cf193608741e684c71ac62f3c6f284bf0a3215d418f8ddd0a4e34c41e8c03109ba2f0c0f943cd879e049418d8d3105de36ec1e7821d0636049464d803103de1b0434286b902321b3418e8dd900a60c846f0831f1bba0f341e8807f0e3a09e466d877504a235aa1e8c16d05b233ec36b829f1b590f3e18d812519360f343fc822d1a6107ee14f8cfa824b20e4092831d06360f3486283cf03f628fc1e8835318e618b436286b91df50f460fd831b063a109486241fb879e0c6c18e8d63097e131c18f832107a208e4662851b0c1a15d42c781990eb60d4c6f5848503f51d6e18f83211952328c45c8cae87a30c6c18e90c509c60f3c0928d63079a12fc263831f06420f446548ca3192a08ac0f986b90d7e1af408c87610eb61b5c64587830bf214645e785751cfa06623c1c32119520a7c150893f0f0632ba1e8c31b063a431427183cf024a358c1e6831f06420d4c1168deb1b860f440f990790d7e17e43b086eb05ce05b467e82ab053e12146fa90071b610496157831d0636358c1e6801d098e0c7c19087cd218a0f3c271812506a608b46f58def1b6210941e881f30b3e086483c86bf047217e43b08dc305b22a4c67e82ab090a) (ReplayFast.packedGroup 6 0x5224b0d03103dd067688b8961033915f613d857c95ef0e8c57b4b019b4a34643dc8d7695ff192c22e4ad19a4e354c10f8d7a8a93138484f43659d02152207ac0f5006e0d9455f4ac38fe210d229ec53d1e4521960f688650fca04c40e24abf806e420255ec5e9226d1dde29384d6848f091c3bb41978a4e065a55dcd831a56087c6ab48a99a5235fc10f8d548d0f024c4a8827283cb41740f286868d1708941158d0c84c722a413b8898800700d43458002831f34046ff8ce11c06098c69d401b8032006c00b850b031d283e1d28a0e88ab11540de46239362117200ec4d90c4600742a44ab58a4e0c5c26c85991cfe39f2549cecd049d1c2604d8708951b358469f821f1b411a0638c868095170d5c11687c694eb0b641728aee94e33bac847811294cb1e2c276905294c70eec720475b875e1d6a450c3b107990f1607080d707891d8e1d283850ec5227e7eb8ab48753228444f889914963f5c1d4489f875e0e9444f8fd714c522865268a7111420e8c7eb8a6494df26847e94a6d885a111c224865500d6274a527c06900ca0712121c599048525ae4f2904305da39ba331c6632202390c4b543478c2a0d1a141c0cf0ab20a0a36fc2e90dbd290643e8c668b43174c1bf85a10b46162c2c9865486ff2af42e9406b86fe01aa4e4c37f139114061bf850087ab0dfc1ea452d86fe14b2228c37f08a127be1bf89ee8c170dfc30546d386fe1b4a398c37f0e6106961bf81a48a570dfc2954a1986fe39d2501c37f1cf527861bf91888b530dfc2d449b786fe37b242bc37f188921361bf8f6a908f0dfc84a449186fe12422d5c37f0b5504ce1bf813290670dfc72b482d86fe3b12412c37f1d41207e1bf8e4a90130dfc72d480586fe20123d6c37f1c7119561bf8654838b0dfc0e2479d839a3a1c76c477b86fe16a43bd4777925218423abc37f00d60d3239bc06104763c72384ce65006e4082245c4c5097a146a1bfc48b06fe30e236bc2b10dad0f4611683d08cb713fc28d448d85b22baa245c48b091a119e2328b8916fa11ac502446588ce282c2328a0288cf119c2388b8288c7118c237881e88c7280c23189fe8c5b144c40585950a1a22e21f0c64d0c8615b42b483d3860e18420cfc2a7033d0c1e2e685c709a90ad64f28fa2851705b41f0424382420fec1e9405b90ae016c2c182790f59016e3d683070042004c02d80c70fc620cc54b81cb0c2a15047a8846108e23dec426405b8b0603340f681e90f3a21442ad865b0fc620cc0e58f090c2a05f43d182430e0a1bf438386930daa1bbc75e8fe7056a121c02d8737108e1c24316840f0516209215ac61503da07a480281ad056a1dda183c3070042004c063858f152d0ad615a87568fd717a430847df83d2183411f44c188d613023edc66f1fed1dde2ea917d10491cfe1ec84348e5b156c1fb406b80d63e4a264c0e5005113060bf8e970e7e43ba1eac53109da13f4714800d001e0d3c1ba89a11362396c21840c181e200c40608a8a800300040028146877b04841ea41af8992130428e419b9abe31cc1ab8d5880df132427f84fd00de00a20c7c511031d05be152816e831f26c40c3416f808e02d409e80a3025605bc7bc83bd074206bc24b851702f245b4014823f03ee082c103873b0e5a063c35387470dfe1d6c3bb848903362c1455f89b705b203540aa90fe8337066c40491068e5b1cb485c8a19033627823bbcaf50eee2e8a0cdc6650d120b6c2ed819a82df145c0db817900e208f43f2823b10ca0b2c0b787c10fbe1fac0aa86d882df19e40e6818f0d521a9c13886ff220e20b40b787da93af11d425281b101dd272627f81e909ce18247258ded0a7613524e2c4ff0476146a280c5011619002e0058f9c8627002c18943e380160f8a07fc00b01fd18960058624848f002c12341ab801606aa4d9c00b17b11ece00587b29363002c81c49a180163a621a2c00b068924fe0058ad09253002c64e48c980163ce245dc00b1e1522e60058f308b63002c2d845df8016177a433c00b23591b7e00586de90cb002c8e6485d8016396242cc00b20c121260058f889083002c7f4483b80163ff241cc00b1fa920a60058eb89043002c797480b80163b3a3c9c00b0f2520160058e3a8ff3002c71247f18016389a3f2c00b1c2900a6005802889ab002c26a44c78e021bf437486ef098d1f362d6844707dd152631185488f7300ec3dbc59b1d6d1ebe0f681e905d6009a394c3350e5110be2179090837b06ec0de43398cbe0ce2390c1cf0e411e6e1428ac2861b197c186412587e604920fdc55b03f51c7e10f871e8f0713148494769807e3bea193cb5f064d1d760eb8b4e852f134c14b475b8cd6202a122c56704891d4e09a82988b3b122c2ce420382be080a34ec5690d391cde02d8bf48e4b002c12d85831dc51c8632e89b08e2b07243dc471385ca434a14bc5ef052d1bd62ac91148de7197c89646e38cb243d236cc2e521c11b0e0e4879a8d6b0b7c7dd46918bca450a347c2d920f91a2633291108cff037471746798f5e19e4416467b8982132428d42b5856a06b233cc2d905b61f6a316c0311519180e0f681e905da009a17dc2291a1d0ace30a81db090605f47ab84710e8a0474377867f05660bea2cfc1d305c20fda2c1c80509a3180c0f481eb0f320c1e18385ca899b11f425244c78ea60ae2182c00b01ba)) (q (ReplayFast.packedGroup 6 0x299c8b189c6958b2e24502916316d51fee32f8b5c836b1fec0da8ff915d626444418b868ff70bbc3fd4a8d9d9a3c8a13bc277154929c600d8b9a8ffb14ec33047fb8ff6094477f8ebf0ffa3fe40da88b114b51ff6178866d0ffa298c3fd8eeb0c1a181c06280c31ff206d424d86830212041c0808943011e3b6c7e9859500be194c0e282a516fa11fc5988b8916d628141e7847315191ff612b87fb85e214443fe8a970a163fe40da8a710386469c41289b108f62094288860d152e19b415282590a7622ec2d4841b06561fea538c2f10ffa126c8648edb04b23d9c83183de8ffb0bc43368ff9036a153c2a8850b0c0e18342c7858702262c3453889430caa22ec4d885a908f6105c61d87fb91c62daa3f7c4cb0a7617dc32a44578b52115a3e1c7f1086d107e1a2802908f6107a0dac1b505aa3bac3e147cd90161ff20dac1b5047a1f34089443b810e1f943f8813308751f361d082d521711f0e15282a70a061e0e210846121651d0e249847f092e37ec7078d611a7e36846b787431a09140e24b90b288cb11842328183092d035e06b8f22815b02b412744978926140a20cc41902662b121c1c7cd084106d61788383036a250c0f483bb05aa22c424b474988fe111c20e44978fde1fec85887c28707125c2858383036a0eec2ba85110b16001c4128741136230d42328e0d1bf63684655852707a234fa281c4ab08da11bc50544978b1e06d21efc00710490e0e0da81092192162c2c7849b1db6001c79182590a76209216ecf6704b106d616a81b505ba044c061851107be15842b38503231e0e0c55c91b1119a1e0c5b94383822629c406280c322b2358c8d5838311621fba1c1c649092600a41c18b7287bf19b412b859485bb06d4335849305aa01c486489430a22126c76d84970c92202c8c781ff05ba0f7c67e42dd8cd6076c77687350e9209dc13882dc892f142c28882d5000e20944d88b7287bf11841ef8464836b19b42c0856514c6125c2988e21036a142c30388091e66340e864894313620dd267ec4931f8612ac0bb8fc499bf081476d4cc39e0a13f44fb8348997f0a247f34cb39b96370c6dd8d2b06a21f1a651d0910d063c9a608cc1113ed327639b89f70729325e149880a98df043408281c48e3f0a4c01345f18be219520f7c287224207ba1b3c3670e3e08b41158c6e987f301c10f8bec985b423c61f83511153349410f8d508d1722a43458c2c98e725f46c14c51995634fc1168da0947f3c74458ca3f1161312e6c6904d1a31311604f8aba9883230468c88d11b1930fe847868312ff35e41a88d7a92fb32541168d2a892f25fc711897d092d0e16003881e82eb055c0ba83850d3d0c263328308987b169c4054c3b808625cc0a74c39845e08846394aff83ee0854416c08310590ad615a840e930b0b841718984837706ec57f43eb87d6238a61bc3010ff200a40e2813505a52d2e5a581c4986b3fe423d4c33868a02ba618c47113e128ce49d82d9146528c616c8a3096fb108420e844908f511a63d48b6a88c7118c5be8b6b08d228122e9c9b70ba507e652281f9152930be01e8cb287bb05841ee4b7191c610fa133c15104ce3cec49a49ff82ae1b6210bc567042d10fe5b8843f13fe2dbc18d8b6a89632a5452284b115a530b668b8d4b044235fa615c789190530a60188ea6984f1eb4099841c851700bc14546678cce34ea610cc7906ae35aa0fcc1f915a5307e18988bb136e184260dc7a914e50f3e5168a5b14a6288c1e78a569097173c4254c19881e30467828fa295bf1b4c15647cd8f9a10722fbc4fb0bed255e56f898505b6255a604ce230b020e5429889a095bf0b641728ade98070b3c5fb86410c9a3882600d0af1af50f361e68b3097fb1efc82a4bfba26e06fc7174bf78be60b3a5face63047d2fce0df82c304e52fa60df8ee697cf3ec40494be58be60b4a3fec53f09a91fb65ee823e87bb0f7421a47dd8fda1ffc3fe87210fb92f7e7688fe48cc3001c32a46018cc2180226fc4df09c621d46a24bdd89fe215a5ecc9b70b5210725e9c66f1ded03b662480ed19bd2f4632686430c212f3e07f829d02652f3627e8ef29797193c0e08438978b052c0144bc19b7a325c1a98dc4976f34c41a88d36976b1fc40e24b99800e2e625a5c0171695116622c861c975f410c5d6ce6f03cd2e962d48ec2838706d40e1810e974701ac1a74ba1846208946394b9f973627840c34b9d85b242e25cdc10b020607125ccc5f30ca9086603282189633005c58c4b9785a20a6c1694a4ba172292a5cac25b0b060c0c32a82730be6141c10c4b938ace096c2c183030cda24a432a4b9193861b9c51e4a3985b228e25c1c82d04312c660068b188be3123c2f884d48f4b0aac3d24b8191ee21e434788bc96e711948594b69936245aa5b2c1331d852bee4d282d915f52d7e20284031bc517ce2f985ef09a911761a2845c96b714e432a41d583aa3d025aac30705592d3e29984d49697007c0b44b418f5a0ab220fc133083d2cfe32686430ad60f4a074c0a901d12cf600381c496772cec65648638a0e218a59dc16d1a0d2ce60fb80830b560b2429684d4964b0b645764b1f85b22c2a58cc019127d16f647b88ed0b7a23e2096c12d005128465088ffe961f2c141684b0d836a070c08a4af7875e2bda22bc9b108ad2c16320864d0b29052601a869b0d1a) (ReplayFast.packedGroup 6 0x279475d824900da07b42c08061013e388c00a816f07762c1414b82bd13ca3aec124806d024613f40f68113017e20e428e804309ce230435082be8b03031441c42bf9af2413468942bd89fa0b444fb8163069d0a5e15e82bf172d01be1158c8680c3027c0f6816f052e031406180150ff20a6c1488061108201bc2a3851c80c3030c0f680c50ff20c040848061161d0a5e0f6809f002a0a6c14b90b50b0216262a38ed08b033b3416885f30a8f1a840fa42978536027c766816f01d615d484790c906e60a5a0ffc6a103fd12fe53582e512710a5e350854682df095c14b406183da041c080806102de071214bc015052e15440f6854f0be60c042c3858d0b1e16ac8ab88b909fe0b421b8d0b306e23f0a246cb75224a26421e9cd290c3e36e21b8ce131e761c140ab874d16f62de425f8a00852f005415f82bd0aa207b42a785f3172d027e00a82e9013d06d6865886c813f027c12b809f002a337c0da820d8aa2153c39b858f22ae0b2c16881ed0be506d62a8854f22da044c85a85890be616445fb82d1041a2ce204fc015013e031406181b5021208ec58281c3a29623220dac09f002a45b406280c3052e144c405850d09aa1fe418086df047e19043238b050416298c5cd834506e2094429f416f826a2082029cdc3192a014c246409f813e2a5c00a825919be1cdc286851304061f9412685f32276135204fc51702260eec1d090b5152e087400a80eb0aea178c661850d0a26096426a82410a9a148c0b7832f013e0f3c5208bc7167505be2a390e5218a2f1c0cc409f99aa37546c18c9516e634aa027c45f080e188a00ac1b5013e00548b681c30186031402787f10b02144c28683d3047e07dc04186790c82193458285ed14c6040c5cd883b1e0a05bc10d80190eae1cfc36985a105591d5e06180c50fe21a2e0858b9e8cf3031406187c31fa601b4821882101b60f9441d404f813e06d400a81c3047e079c12881c3036a027c10e83d31dd6160400a823f0a1a03ac77f821b009e2ff4246cdd51b7632546958dc309ba0d4c67c40158b02027c0e18eeb018a030c05a83d3036a021411d8109020e0404582848d002a1f945e787c2891b070c084809f1dd60f4c10e81b5072a12322c0c2570387160408985930b1e0eec0e191a7036a027c8b685130a1a0f4c2ba80eb047e09642a6868b1d3e38a4197800d0022086c06d86d31076172415645818cf2027c12c8a9707a606d42ba80eb0b02423c2a6868b97fa151e2a38e851ba9160604380850a2614342c08e23077628dc058834f160a1f941f287c28cf3027c1e981b50b1e455c5868679123a163c28690a5043a123233cc09f010a1434711834f0476144c1e981b50d1600560f585830cf20052345c58d0b0e22e460484b18b5210da16dc2db12c912365fe8cb287a7145c04f4225891a26420dec2d915f1027e0de809f04a23bfa0dec225037a299a1b3c135038908960da8ebf188906f604f866d0a1614440de83031dfe159c76d8ad104aa165470e8a3514e22e4a0dec4b111f6027c336836714c61a2c2c5810b09620f4c11281bd1d7e3bac5158ba1114d08960418229044a2f220dec50b0cda023484887570bd2006c0de468b87a612c4336836714c6027c7758511036a2c142ca85610c2228ac6b18ab9102a169446643d386ce19b404f81090b2a1584582850b036a250c1e944b189623afc0da88910cda0d9c5318ebf036a3492258c09f0cda0d9c53181090d063afc77581b5187e1fd434584b0987f027c33681b506ce04242ca856114310d9e12b809f813e044c0e1858f0b260d9c61f84e91c520964768851d001e3b6c7b38846987f06d41b38787187e3b6c0fa8ed0987f027c1b381b503ea3afc28e84fd1b7632546e1835309612e465c88a60879f26444b489970dce248a1b3c09f022606d41e7858f152e469c2c981c3183e2b4428883bb09960d9c4258e29065e2e26008904686cf28ac75f82590a7619542f4808d218a0d9c47d43cf836a027c089858f152e469c2c981c3183e0f3c568c24b1dfd0f3e75f809f0226163c54b81b5234e164c0e18c1f0776096429d88910caa12c42f483ce946328c449c475fa1021d7c73e45479b7633546ea8dc709b600e42a3875f21012866285866d1711027e568809f0f0d22a62a682588ffb0b5c4ac43a3810608841128bea813f06d424d8edb143219b453186830a162b4454b82590746162c04f86110ffa0c1a04fc1b509363b6c25885e9013e0f3a1d1c4b122ae0e8c4544c3585c20b5c4ad4ad1a11e2b42616c66d0c212b460da8a1915a20e8461690b914b530b624d8c4495c730fc0414ad1836a096424d8edb09622b44341868b1a2d2b4682c858091532d5c1e7468b8d1622a41a88ad0943330b43c38c2d0b1e2c348ab858d0b0e126c76d81b50a1630d42c0868314320e8e34584b105ae2bac1d18ae2986b142c2c78b0d0aa2153c6868e231a06263c4044c2d8b1e16342c3849b1db606d461a89bb1e2e30b4692c4b11a2f296c8848a529a1b43248464c2d89361a2c5688c2d096133f6285858d0a9e2e2250cc4b10fea0f3c50c88b8986b153c0da850b0b1a250c5c4c31307a522a64548d7896e703046e34277a17209da5aed0b9170d29ce2388b3694cf1e1c0ff4a39947225023fdc1cd0ff5271e89f880a93032d444c08b4322c627d249dca731276))))) (q (q (q (ReplayFast.packedGroup 6 0x14d600a851e8a4b0d1422f44bd8bd630da25bc14f095f001c3d6436786023e9c098c13106cd114630f8d1284c3425c2658260888b11241f7437586ea0fa629a8b5a8753291452e83af14b50dbe2fe8fb9065100f622283e880731d4c01e803919690d8e4428a5c865324b43e24325909a2e0a18ac3010bd614b217ec8c30651099e5e585f0842f0b8416b89648423085c4688ce71a22429c68f41e388fa0dbc20e418ba31e0c9432a412384960842047c5eb06c5000e84781e30b460a3c003861721920244133808f0742000c3fa8f231e061714120849b138a27242f581f51fd6062c1708122851f130c25d851a84cf1fd42d1851f1b4636346658007012203ac4b98d19209a1c241f88d951876230467a86090c0a0fec2288d98811f023c0f1c0030b4645cc860851e811f02442d18003011e1fd428f8979017e03ac12c824103c620e4133822b0752048a133cbb71a75078e05f8ed51071023e2d1851f057e25bc0318a91011e1734021806080070a9c152908f0006168c30b886d017e0bac16a8071012225cc24d88e307e217f42e29173097a3b0c5ab818b04ce0a045c69163140d062e4c9828112690626237846d13f5025e48388d28007423c43680bf0c2e0bac2fc82d50fea168c048829b04b2090424d88cd0006025c4648ce9006a32f204bd04d007230ba001c87501d61c442578d0b19d232f46978d351a422fc40f18059023e000c0c4831509ee166c803818b0eda1dc408c8675096e1a6c851828f012e14940a381550d660bf2257ce6d0d721b1407585fd095e096c3c087b71ab6391c6ed4781999a1c246d54711a09a1e0438887611a86401c69148cd941a34cc6f48daf19ba1eda464c037007632da41cc5a310710ca610b904d0652347c8328d1090db1fd415386170bf2423c461829b054a230410b904d1972347468f8d1120ca3ad22d9c6490b6621723e2c7c5166121a61f98e0a90bf24dc16c8a2e907711c44934839948a0a04599482d84f6289a3fecc3514611fd62d187b189ca41ac28d40d181a227d45078a168f4b1ec43d247dd99da35241fd8d4c8037006c47d47cd9b4a36341ff8da08f5f0a045c24793953e2db457281fd13151e0e42e839c8eaf20a41394753999200d4678474380b20e4239bc8fd0aa51cc64c288fe8e473ecc424471d940e2e1486c8b8c8cf32dbc4c589ff16cd185e2d1851e8423084426a45e189961782044c011011116b6210841d08ea0fba1f5c3f107d5168e00a80908b231dd4391902c8b0300c45ea428b87fa0a2a0fec1d303f910fe116843e8017400c00543e389760f8a1b8c56106e1015e17280568aa319a4556454789a220ea250c4d10f250e8e1d18ae2839f073c497448d807e3f62231c445080e12ec1ba801f097a0fb20f0c1f71059072e0e581e0844308845574317862e185a1acc13706b11156181873083fb156c0fe443f80621c721ddc01521990dc633884a086c7452c41c431d858a360a169c04305590b1642f895c857f34644638d8c857b33bc2028d70856b378c6f3840319f50a5e00a805b0f9909de55d8cb2841b21a4106426387620d8a10bcd911ae634543dc8cf0841b227413c8a24836b25fc6bf41af84fe098a0b1c3791bbd04d63a982ac82472e4452d40159ff2005204fc9b108f9006e17087fc802b005404f81230b1e006c0b191590852455a091c123002a006c0b1815f026a1ebc4104135802a006c091866d037e06c40db81350b16213404f8301152e42d486482591ece14ec5018c1e8037048c00a801b03070bac2594135824600542f5801b013e142c61182eb22b5048e0918257026905be1168ca6826b048c1288eff0306030c062801b013e005418081af1dd61fe409a84e7036a0e841dd8b9b041a0b5415282b516fa02340b788a7217209dc49d420d8a8e04d20dac015013e006c09180c5018606bc3fc813509ce3bac76682511dfe060c5828c0305a60b544f282a5036a358c3c1816e836b358c59841838246042412b809f0036005458290c3085105be2818980826b2f7c28e41238246044c2c7809f026a3b347918017147e07fa09ac12302260eec00a809f10863b342c983a1234e0c047d98eff1db639341208ed109ce13a435081f5058a0a9432a83cf03fe013430e874918a221240c184651589048e04f81230b1e04d48648a8c826b027c0918edb1da2139c00a858b219225cc49f8043211e164c3508135030e07d4162845516fa2dc209ac09f1db63b4400a810d020a0c0450181f48247048c2c6809f0b0e26ec71185510a9e15048ab908f0036005409a8737041a0b4c2ea85f300420a9c84687dd0b0607ac16a873b054a06d43a1842108c20c7209ac1230b1a027c2c385510a9e455c847801b002a3ecc8018edb01b608445ca8bf709aa168c2d689b105aa11ec20b846306d610fa091d08f0246005400d9157160a0b3c04f82d3042e165432b82d500e23064246801b002a30648ab8b05059e027c16982170b2a195c16a807106e1048e00d9157002a2c14167809f054a0a9c71180bf00c32304625401b824605bc0308015060217ac08180c303da03143fc810b038a04d4410866d0b16006c32a416f8246005403085eb0cda05bc0f683010b1619542d588bb0a760962091c0610cda05bc0f680150b2a144464b406180c2027c711801502de0eec5828297057a) (q (ReplayFast.packedGroup 6 0x23741428b3292cb001c099495d96de262c4418ae48e8700dc3a140e181c20e721c8c0590721255668d83791b1d252e1a2845e82c7058c69d485f8c82217a2dfc00714d9166e2cd85bf03e1250e02d8bdb035524fe6458dad06a636c21c8c25d072124f64ee8923140e07f44e746518696410a25cc4891f99128611c865a87df105c32883ee86973aec25040e395ba038c073834a8943128478284b921cd24ee0d984a4926f0f5c3d882ef0b5d089e113821f18c924be2d783d6925b001c296492582063f02328c651084124760038b64921b32bc1fc8ca8911b223482c49078e4a09b247fc26b109123f625089e491f739c488348e583ba240a1facd8b1b220fd46c748d59f2e17141e148cd919a09fc14088e491a73aec79f82f88c3f363430f8d1891a312bc89e48cd91320a14526441f8216107c5cd48c983ce395482144c9954a09ec5c244a19d763c142508ab704d9038607084c8913f01941ce48919e9a38645994885873a038431d487590ba0f0a438d1b30785217e42f843690db34f41fc8d4290d302cc3f84839938611cc530436b86d621a41ff883890d321a46f3407792f6292403b88de8be31904323864d0be104de09b890c846b413411a485f8c8e193432785f0815f14c4057483987ea3782419c5270ac1117e4d8845e9037226c1d88a5a901739a466a40e5811a0d3c00b80e50c7638ba162c0150589098e64a82631b751fd646e827915291f564c382d915c1179e17082d712a90a5e2f38296842b26dc45c41c582ca0852018c1c5002a016c67e81c50a2e00c21e8c52707a11f162948560838b08fc0e280310b1e161c2c689bb1ac507160e2823f0e611c5e62a8405195d13c664d80f119b50c7600a805b138d098e1a98dc2842b039449241c5847e1c5a0d7c0ab038906964388b86818327840634031834a142c28880310ce206bc0fb808309e2162c10a8605139226dc17a82a10966456c0df80c0835f00c40d781a5063a06bc0d2826300350c767f585eb003506be0d2850b0a2200c4338831d03ee13c4041858b042a27244db82f5035e03040df82a109650c760d2801500b606bc1f18a18835f005418e4053835e014a0d2c0310f8a13a400a805b1d9a210c28e8ed1101613ec1958e491c5206940078a8c8f8b1a8438bc1f50e2d1e464bb8ad30d1e2cd2228c4511af11c5e28e84fd0e2d111e27e84fb179a443c21982670362111c25241a58ce2069413981b3094a11d430e44b1979a13544d084b08ac313745e18e6c897f269c25f4229936e0d820cfc5670e45030600a805b02463b9a018c0310a1603040fb84f10106162c10a84150c0a0bd415084b317d2456a060c031018208a40cf801500b628642b0866d135e213400d419f802a016c50c83e3033e098e1508026833f098c51540c18062144428580c103ee020c278858b042a272417a819f0f22079c38bcdc3192a36ec1a987168f23392412c44f18a22005402d850b0cda308c58285951d7e456c61e8610842b19b400a805b135e184442683130f8a0852060c031002a016c50c83e31b06325400a8d57044e098c029c9cd113100c63508ecd03ea147476884f109fa360c64a8d57044e2d4c6ea81f51a561374018839104b61e440298e4919aa3c8c06080b11b8d014e13c805284532e8411447c584960bd23c0c5670015098e52d889b144624d403c82628ef713a47e8436589ba0d940f9406780ce023200ec3f500391dc616482ac8e1f1c3c6dd41878032061a3b6c4751d591d662e7832a842f085c51c47538b5a459c3bd47358a761872088c1dd022110560f58617060d0f0600a83c0852f191c2f28296881713f45d141cf8eb2073a114cd83190e08a46a742319b06105467a406f98e601bc639823108151c5e69588c71b751c460728f1c85f70bec448470d8be60b4213ac57104e91c2e4d7884c84eb039c13a42f589fe0bd2362c4e51da11ace00b8019129601aa0c3c017030e293a329c5f30599185e29b853b103d141e0988298891b1eb489e444583a61f52214c14d1789102e643822f1a310bee61c82fa8747395470f8433086a141c51a406f80de319a1b7c4e70cb50bee17d8c6686a31b4c40d829886871cd4598405f80be0d3a0a4c18d02910aa65628990813b14b41eb40978ab615644e8405f9d5a1402001c09100be0c0c00a85fd000610a403180910212010402f8653113e0c0400a8c0d012e0e8c6038a2b127a0e9442f409780be000c2148063181602440848c0d06020bc42fc908f17d602d4612809d053a0d4401f8c050552305c2cd8dcf11aa0fe460a840b181d017e8478445012e000c048842900be01040318109002a1c3430b835d12f2006c1b78dca812f025c0018091020e10a44198c3b07e2017c0208063021200543868973088a185c2fc8b570b9e0d74245896f145635e46898d471af635fc6c4848d007e1c2c6e787170b320d0c6c08d7d08a60fba222c2a5012f423c30b8003012204244bc80910c2e000c214806300be0424020870d012e0d7400d8276812f024400a86170d66122c001842900c6017c5ab8107106604044b9860d088a2d94471809100060054020870d0d8a025a222c421088a1072362c25121591ace30b80030852018c048810902020054020870d1286122c35984e70c1a1e0c6cb8c4511d11ace0488003021210a4031896f1881) (ReplayFast.packedGroup 6 0x19e45fe88e30406053a054c4190772000c084825903fa06d400a85fb06be16bc8478105047a077411d80870a3245243ab84fb04ce18fc3258f67003e21c43b6844706fe02a4166814f07d62aea154c6d90bed099e00a81fd0a3213ec1af8419020a000c11d9149077215342fd85af0d06423c11e8085010e01c415489f707da191413343ed820a07740428087043a10ec32a801f093a10cc22e83ed17fa0fc41f3cdbb06f234aa154c0150bf60d7c0ee80070caa127422e83ef07ce19e41bf836a83fb10648478003047a143c28a81fd0cde0ee400a8871020a001c0018087010a0774154854d03d619bc00a85250fca09341248929100a3faa292c133062b252c23e42a983d619bc123824d0052453c2e7864f184d07f60038003010a106408283b9211e08ec856810904b2150428a80150cde21c458385530a5e0c5404386832046172c31d860b0bc211841d081dd103e1494637817908fa24f4154813d002a15ec5788b8d132e07f4555460b8742077400a81b7038205a4305881f0266309c47187928a4b11d45b285248af7197c0e681910c521aac319857b1639016627b80588bef26344bb89490e52262220cc9790bee106400a85af002a0f5c12c45f78186000c00a85f70fca25e42fd45f78bee04040ee8003047a1eb4098860f05590dfe273837e8c1f139c08081dd211e000c11e823b06ce00544bc851909fa2ff413b45f78c8a3bd220cc25104a625e400a851f0bf6106400f85af03ba3aac7914419810e21043f280a5115906d608480150a3e08f4847821d0bee06d430743ef88320aac1f7460f81d6332c6d187351b2906d600a851f0bf616bc0da8109077222a20dac83f010a021c619823d03ba08ec45680a703560d9c5fe81b5180e2ed41ca45f7a1ca0bfa2bcc8131ba502ae00a889a80431394010853109fe135405580b1003e005c007858f0b0e163477389810b522e6446480e10e81140e30785930a3d137e653825704a232b463c8c870af214a41528c6700de2f1a1cbc47507b2275c2528647223102be1cb839d037e02ba248d043113e086a1d6cb3311ba0eb45944449864e423439544439336058a213c0070921100e45e8879110623da1e6c9cf04f2223a1ddcbd90b590af65278862855311d4613875281030a9404041c59b4a346464388db1a9d035e0ee80dd0772045a040c2ef05d208e416a808102260e8400a85af07ae035c1dc8f970e7607141e6871d16ba28bc2218637084d071608983b90579035e0898015077e0eec47280d681030714775801505de0b5412880810ce6100c23f82a91c0234fc6558de315163682201c239215a3bac00a82ef06be0ba410e83f10842107423d874907b217dc32a80bd1102187a15ec015057a1c72040c1c522b23de400a82ef0b5e0f5c77584df0472087407581dd1d4a328c6b18080857b09ec55b41f1914e187a0e2c1031dd60bbc174823905aa005406280c304a209b40f88673038a11fc15485031c1e34146d08b5f10d9071600a83bf1dd60d7c2fd83f1038a17dc51c84210e92195405e8c4a838b040c0e241f19dd6018406280c3020609b455c80150b5e0ee4748810b07ae3bac26f835f0bf6087456287f117362aec471813307da10f422482b510560af40f886b90e6640b46fe8dfb080633fa562c10b02063bac00a835f16ca238c55dcb6d04f62a7a55cc10b02063bac00a835f0bf610846138475104216b40b2868a956f2aa453d888312911dce50383af1409020604087c71ab21dcc64d40819a62343c0408c66956700541944aaf84f62aaa39bc0150e6d2ab66358ca518ae31ea546c015234129c61288f028e6b1c2468c441fa076394c67b41c58fe2071420f42018b561cd432a405984ba0164100486d95662e9a2a5c86d1a61140626e854b15b10bf6280834e807300e417e476381aa1d8a536ca0704f6273a4f8c015077d206656b89f110322d1226fc4df1d3929ae0f4806d0051299e23889de94c7464c8b94a4da026229a51fc5cf208d28be5028b85145e2a9251cc47b07dd1d4e3a9841c946b0e9457a4a31904242d2517c55b084521de410810e8f13176c43b421f98561e2462f821f18e1289e1028f9686e7399c298904106e50fce1ff83f31b3d2896773821904dd283e0d884b089d713ac2e940f59b9603d46c14a0d91e609e455240f599aa34ac6e380f51bad280e3238524922f001c2d4490f88e223e231dc63b16ad07860f0821a91b3264c14288788453001c11444f184f22a8a127c4f11b1902a612780ad01522d2a154c49705510ce64878917067223624fdccab01e2338a4e8cd9b07f2369a074c26901d1250e3648942939b0054583408f85d6023a3abc4d10ead1606270858087c713441f1412d83da04b2435c1eb169d214602d801510d5197602d801510a1177632e85dc92c300945e747638ab21d8a217c42f2025013e4d8804e8fdf14dc3f7486983da2ce22d0c4e70b4118ee0db81bf10d106be01b8960815f02bc0d7863a938f08144fb485f8f861fc442f49c5993232341fc8c92937717cc2ef405599520154624445791f2223c23588f0837713140dd8456873338bc1cc856d069d269e47c8285171926861358f1c81eb138407a43c98792130247fc20711fd21261038848930f3c1471b88c89303212410d497f800e211a4bdc23d000525ce00890f692df))) (q (q (ReplayFast.packedGroup 6 0x21ec5ff4097804a0164053898f0666011404b800304763e5c11e8109074202a410e8071002a03ac3088657017613248d0873b1e9502ee6898cc71aca230c7304059808a0094001823b047a042410e80eb00b10116001821d01a208f411d80a70a2a00940848097017601141bc83f103d602a406a885d17a2169423f8578808b0ddc00a80eb199e00dc06a8569071236dc6368abf1b7a1a343ca86c1008a07ca06ac88d054502ee0688025012e000c11d8f9706ee08f4053850f0a2a042400a80eb09de02ec6678db7006e31b40b48dbc817713bc0018085066607ac08483a10152021c11e821d00e2022c3e3803f0d821a341ad871b0e96335400a80eb01762afc04a8d7d0e7600a4264846509290346001823d1a55025e01280a913e101666958d69012e12b42718ccf1aa236d46bc809900b1025e7308cc7199e3304668803f09ee0e42022c4e109c636fa012c003014e02a411d823d043a00540a88683004a040404b8045065237346bf8dc11aaa34a466984e104f613dc3a14045812e000c11e80a9014e0544341802522ae005406a80450c7a260c6e08b5721bd011600a8003047a029c0a8802522ae025c3358071047602a41ae804501a21b3c4f14045802a000c11e81510d06025c3358071015208740bb804506520f4a06ac097000608f40a88683015200540228b4c812f000c11e823b0152029c0a8802522ae0d7400a81070a82065485680d50f7603540b1819d129a1e3c39d8096833b0b640e98af514fe15642be40d582c6067406a81ab05b2444c37a855b14f906ae0ed80970f1e06ac4a94097812e15f448d41ab8f1e266430a894481ab005406a8b1f1379035600a80d5159e1c844f140d5802a0b644a78971133e24ac06a82b2833b058c00a90e3033a0b644a3878f1241067653c878f13b5058e00a863d05b2058c57b87bc82c7005431e82d902c506560838003014e1454287801502d3178443541638f7628d456d410781520544012801504b2153419480eb1bee34ec67087091c050406586850f0c0a182408083070c2e041a022cca10089041e2968258820314540ce4025814e058c08381010b9e234405381630b9e041c08080b5000602a411d8085053a009409981951041009600180b5053a029c28a81630b9e182430281510a1e02a40428087002a05a4012830707d2252c23c8329234505a600180a70a1e054455e8515015202140b481ed035606d20b4c003016a0a74053823b02c6173c08380a9010a021c11e802702d227840ca8028836b000c0428087002a07b44a5847b08ce0ca4700416382a2000c05380a9047a058c06181b482c704040838ab3201e12341f88003043a058a0dac107020202d414e88650559054600180a70a2a021404380dd036a02d408381510c0a075400f802512c21f0c1ca85c70f05075605381b5000608f40ea87e507c23e3a0eac0a702a2000c054823b0b9e06562c181eb08fe06546cb91bd0b06125c13d8850832b00544454151814e000c11e900f02a1053e16c814e82a3000c11e80a70476143c0da81fd04ce009c0438085020e080c01484cf0a2a02a40388bd1135e3f5c33f8333072a263c308865702a210bc2298e8a82a310dc0a881b709a6133c05a9047136604f422d846103aa06543548719106a0054443835a83ab00543f087c10fce221c0ea426783da1f94101cbd11f1d07f600180dd010a06d4083801f016a258405380870a2a00940fe8fd7118a0e520fec64d0b6216ca0dac003014e08f458681b503fa2f4400180a7036a00947eb839504060f9446242038a2a143c33f8625146e14c412c41fd804a181430481fd0cfe26dc1f4862483fb00941f041b5800608f4053850f0a2a06743f2869d036a0c1c00187e504b202c45e8867e836b1a7400a8552833b133c00a8553152d053e6bc83791a25029e00a85af07ae0674001823b002a02a405383bf1f2e0424847823d04b2053c82c837701d60a8c05e81b4829f000c11d80150152029c1df8f97021206741bb908f047a01c4075833309de32740a781b59b0e35e46898cc71afa00fc636419d800608ec00a80a9014e0efc7cb8109211e16bc11e8071036a0964101819d04b23e5c0fe84e70546193405e8bfd13ee0b3414f83eb1895080e0588f2283fb00548a49059054506d600a892e814f00542d783d7211e000c11d823d014e06d43418276836b029c00a8003047a03740fa8fc6829f1cec00a84c9201a468427989930cc62bb2053c0030476021c11e814f01ba06d48e1839d0c9a2ff40e182d1014e455a0dac14f000608ec7cb80a9047a01c40cec333193a005439d89570d6e13cc0ce414fa11e00542fd85af0152000c11d823d029e139c0da825122ae1c345fe41b5800602140da414f800602140a781b584b20404083825910420d9c5fe414f802a0ca4001821d04a2455c5fe82cb053e110a054c01503fa16bc1eb80a8815b0ffc1bc40a9802a07f42fd835f0b5e10641dc8683211e000c11e823b036a02a42738105077204240ee8003010a021c0a780ad06061e7c6138028815b042412c83b904060e840388015015a001c637815105524032101c9f717fa07d20a7c2590a9a07740018085010e01c410189f7029e3bdc320863f08ba205a0a7cbcb00060214043847d029e280c219414f83ba021c099814f208d080e00381f516ca) (ReplayFast.packedGroup 6 0x1634272848f0bda26c489b808708f5020e2c3801500b6014c28680070b1a020c055c5a91171020e2c3801500b6014c28680070b1a1394041821501a5020e2c684e50b0e014c00385170ba63c6c1b58021047a015e0198b2a8043014c28680070b1e16342c384e5002a016c2a7862d0b5216ac4db80ab01a602bc2f88b6900ae020c1ba802117e9034e20b832f083502be2c6858f00a6005402d862d0b0e02ac272808b0a1a02bc00385a90b563dec19380d3047e0dcc070c1bb1e36468a069d08f0936372c69d8d971bfe36cc6af8ddf0ed21b1c36b40af800e161c2c6858f00a6022c06940ab815e02ac029808b0a1a001c2c7858d0b0e0054069908d06e62fd2069c01500b618b44db85ab0a1a034c11f839512e60b4c07040d383ce02fe7dc8490815f153c0558e4f0b0e1634003858f00a6005402d862d136e16ac2d4808b0a1a13942f884b116d20dd489b81b10042398c7cb87ec8157163c0298587000e163400a805b0c5a26dc045851704ae08745fe80f4812b039444283408117025415780530a1a0874003858f0b1a161c272801500b6153c31685f3173216a42d589b7059e3d1c4d88e550ca606c480980af047612a4193808b194d02561748052811736cc7028d3b1bfe049c8ce40578be210ca029c0530006015a029c053017e025415f4053817e163c2c6801500a6022c25481b304a63b9a045c58f017e00540298fb90a9e161c2d18007015602542c684e500b60c9c069850b117626c42d489b70115034e00a80531da21cc40a88a4a817f02542c7801501a600542c78095017e024444040bf817e00ca069c0911ac502ae2c684e5002a016c40488470626147204ac58f211e1e2c78a84e51c523c6c0068095116202aa04ac54f0b1a139400a805b09fe3b4470e82eb048d020e27e806717f612c202bc4fd09ca14742c7858d0b0e005402d88b90a9e01444f28057006200cc04a834901ca26c4069884d01050256272851d122a0254041c1f90105025630684e500b620942d489b11e9e022e23d836b082e2caa02bc4fd09ca38a478d800d21220d3c54081bf03820f5471740518606045c07185a9074500ce003858f1ac613f42c6858709ca005402d80570a6621ac2d489b70b5600cc08b80e3130e17c45b486e08067436c6b18255119222c40cd803300a20d5c486837880a337846d68c9b1bce336c093805109c20c5c82c8ddc80af163c86d8057000e22046b184fd0b1a161c00a805b0aea0254458819b0066308412e80f7050e1b6c45c86bb136e022c64d85811bcd03de4408f1501ee137a02bc0070b1e22046b1858d0b0e436c1298095006222c40cd803300ae03dc64d8c5506f243a41f88caf0c1a13aa02bc8811ac647441298c21012a22c40cd825d00ad02561a5858d0b0e139427e88fd1192079c3288239177e10b443482ce80af15d40f74033800e005402d858d0b0e15d486d888109ca358c27e83331bbe329c01984e301161ae435f86bd0d9a1cbc36e80571a02025478a828704ba35b443585a9136e37fc702899b03aa090a04ac00704aa35b412e87751bee40fc298843d09aa16a44db85ab1bfe38144cd841e80af329c0288033002a15d409e80571e2a011c12a8d6d04ba0e4c04a80c680af022c35e86dd0d721cbc2718033000e2254143825d1ada21ac2cb85a9136e16ac6ff8e051b660fe475b8057202102b665d8ccf19b202b466b41db89fe0bea0bbc23902ed07562cc81210d321d842e181470b8219640b68484836b147c7688030835708ec00141a78052082c14c419d80f2226a0cac98b16da2cac5b7810911d905de274865a82d30fd41f989d0825304a45cd4037806e40cc8504163893e10820a8c21d119a3e5c0a88327044e357a0a8c0150ce212a45448052822f3e5c71f410d876e3902084c28507660212083c4a3094a19c41e1410587820efa06ac1f70b8903462f58f8281530a04170830e80bf19bc426830107720e6c2538fd70896017a053c003190d025e0ab88e6810f19c47b88e2106e2283a042c1d100f2199417281a718b101660018116808b0054170863c804b000c04380a70a2a38a404b8059004a043408281090742000c0538515015208ec11e801501a201143ec89b504b2041c080894c808b03440548015170a011416c80d1012e0164012810d020a04241d08003014e1454054823b010a021c11e8259152e04040838a7f01aa12f41268624820f021404383030b8a20a412485b10fca1eb42e382ac820309ec3d381fa81ab1c7c53f40d181a2029c001823d0476180c0128105010a021c08684bd004e01640848259049a0a4c31240d1802a02a401280030476011404b83bf07423e5c05d83cb002a2c944c940bb94f60b644a4409d84f607ec3b58f00812f02a439d405981521cec2a080250742000c11d8059013a02ec04b90aa817700544c9409d813a011405d8015164902ee04e80590a8201140128003015208ec00a83bf1f2e0e84855855b05b229ea04ec0250006029c28a80a9047608f44fb8395002a0efc4e690230545025e2aa855b0b8a252202cc059000608ec11e89f7072a011401280a9002a0efc598899116ea3e5c2648d191b26353c6c6803f09c60cf419d822080b301140548224808b0094001823d014e042410e801501d6011402c898f012e182405d809d04b102ee6128bd717da)) (q (ReplayFast.packedGroup 6 0x23bc19a8c9e8247025400d84250ace3ecc0ae8051212209fc47588dd1f4623bc19a8003052621e41708c8e80a31444268850b0cda159c42689b11d763e5c46980510245011600d88f904fe298200dc01502ba045c0a181fd05a202d406280c3008a118400a809509a2073412f86a50d4e1bbc37f82c506161fe400d425f839a3d8460e4045802a0b4406180c503fa02540a1811702ba0c1412f82a9066e0cec2b888e9008a0a0438e433b812a29c41684337839a02542688f57023a1d143a8801b0dde1c1c3fc82c4860b2f4c0ae42d1802a07f401280950286045c0ae82d311ca42d41d0873b04be0aa424c87450ea21bbc38382c5802a0c2c16a801b09660a247f38c1c8553097c0a1847103f9050e0a189c284bf1ebc52d41fd971a0a04530415d94be05740fe425d94122c5c5c7885510a63d620fec27f11ed057600a82811715050e1408a06812b025407ac0f5155e2e3205dc30501ad025607a8095099202ec806815d05ca4364536409581ea02ec806815d012a46045bb827b1541025605d80f5201a02540a1815d07720b140fe88830c6a2ada0a1c0f514da02ec07a900d02ba074c1728659012a03ac8bf831115761c1437f86ad0df61dbc12e838f08c211d48758b7f028605fc3098fad1e220aa40c9425d82ba02ec07a900d06221c043bc918105ca0b1413d8689154229ec1748fa303ea27dc284851882bb03d45a440f783a20cda07ac01504ba057416280f70a2614340e982e50cca02ec12f88830616175431885d70bb21c0438286fd0ef21bec37785ff079a001c07a83f10aea197400a82c5017602f486c8a0d0ce219544d8833b08d60b443fd433b89e223c2168c17f1d2e3c3c3728ab51fce20c20aec0bb02b903d607a801504bb252413c887881eb097400a80f5017609e40ae8a9f22fe273a12fc71302b9097600a80bb0b7a005405d88f705ca097400a88f70cca0b940e9830a84bb1c043bc85fe84070bb4608416b9e423d5205dc2c5017609ec0b58517140d05ae05d827b058a05ac28b899282d702ec13c82c502d6145c827416b8176080c0e682c504f600540b590ef0e021c1437e86e90dde0b445768155162a05f47aa825d04be0aec31c81ac85a30bbc2f582d1162905ae05d827b058a005410181cd05de0b6457685eb02d613248a78b6d028a11cc58a8ed70d4a0b46377817d1eaa3f9c30a825f05123e1c737848716ed05ae13d81cd090611c476f87450e8e1bbc35382d102d62c540be90291ea90b4623881cd1dae2c52101c0bb04f609e40b8c8f9002a2e3205dc2c50a2e075404a8aa70cd2252417789cf01762a948bd875b21721d143a386ef0d4e2aac0e984710676050c0a28a9f150e173c16883471fce136480c40bb939e0bbc4a481d30a2e2a9c334820301762aac2f5914f153e0514239833b0d521a9413886ef0e4e1cf40b88aa1090230420b8c949028a055c0b8844100e2035c54e8a87074a156419a8f550b220e0219dced7150d080e4e78aab21de1c1437d82ef0cde25240e99163153e453c10185e922062a8c0468aa1153a05fc30984c11e220df46e142c5858a17f219cc27f11b90c9e0dc838b08bd0c5e2658a1910850c0e1ff8d08860313a454842d3804a044a168d0010d5e1e1409e86ef197e0ab2167c2851ebd0b2e0e88c43189d0afe1038906857b18348dc42b386c629120cbc197078d0aa63cb875e853b00540488030853305b41134293843a385c03d807d10f109f61c38e9084ef048413e4267949209fc46f4261856a2d7c2008e0e84ab119c682424388c6101c198800f00220982119c1292279089e80a8005185108860008c28825304ac0948bda8117022c774403789ba00da054c1d30151086632782bc842b17bc3be40e589a60392086c671021903a6176800280cb01940744213890617720f5c4e10b35039626280e4824707ac091420383ba11d456a41fd85d230420f7c1f5002a2b020eaca8d0fe9071e2f586de838311c40d3cf570fd21b9c3a3854104821a9c4228258833700842ca41978aca0412060c0470181061600a832682a33aec12087a2824f036c2a34125886e10d4282834c822f19a432f8b8c81373a243d9403781362b640cb8527006e11ac28040f791f203d613c8aaa81cb17b45b440e3837e0b3c10c40e19dce084c286821a815f34b46de8dc91ba204946d440ab85b22bf204ad04f050a21fa004c00917dd022e06d8058810f04c428381a7058e2782041c0171585019e003808080af14a473f8e7880a701f40e98669046602a2019c2e5124500862c6858f00a6005402d862d0b0e001c02b84a9038e022c0108517136e16a4041823d05aa019c019808710320a944714087854a2f62033c78b1e2a23dc3c490ca80af161c2c680070b1e014c00a805b0c5a26dc2d48083004208f416a850d0a2e13942a08067012a26c440485d500ae1e2c78d80d308c23c5439d90cb0671015e02b82a50041015e2c3858d000e163c029801500b618b44db85a9004208f44718bd900ad019e02980210472094c2c3858d000e163c00a805b0c5a26dc2d480830a1a1394033833f064e021c23d845f030a0a9419384491b2d021e2c3858d000e163c029801500b618b44db85a909ca034c070408380a61434003858d0b0e005402d80ab002a016c029850d1172020c2c3801500b6014c28680070b1e) (ReplayFast.packedGroup 6 0x92c2a684d50b5216ac0dd80af055a115c078801d16323ea200ec15b003a324a06fc007012a421c5ed8f2915bd031e003825d01ee0edc04a801b1c7e143401081330492144c3388bfd0ace15d426889b709aa151c291824b07c6037c12c81f70476031c3c8802b18ba15845e04133803609242898bfd02b24024724823f03ee04ca0acc0f70ce2025400d805708c2051e11c893b012503de124825f00af006c04a8057040a0f8c07b411b85d2271a07bc095003609140df84d10a2626ea02bc17504ba03dc1db8e7104922ff402b892310f21f3c3e8895912d22624332910702fa1224067879d0e0a1bfc0d6811b0d5a1dbc0ac8c61016e02e433a869712d2265c379814680af09245fe81751ce215d488387010dfa1bfc3bc86ef0ede199488085ff0e262b2c4ee882710462bc42dd85b70bae400402b8f5482eb097407b83b7074239c41248b17141223dc4ca8b3516c605f403c8489019e073c0ba8b79044a2bbc0aa81ad0e0a43bc5c74225803602542fa82c4839f006c04a84d105aa29d47c08f490496089207bc25d074209242ba80f704ba006c04a81cf1322220c5758a270209073e12e83a10aea0aa47a287cf0fa225a40e7899684bb092404a85670aea006c0cd86410ce209bc1628bfd04be0972162c2e91e910aa649182e5216505ae3a386a70e8a1bbc0b58f6084df214c42a8b17171e28240e78b8684bb23ec85984030e0209c412e425f97fa39c47d5910708061c0438282710e9a09747e18fe311062b4a12ec99115d61ad459842498a2e006a112c5130be5045600d809505da08142f5874f1e920514074410f812a03a406d811504a20094087421f8b921744093419f849213443f289030df2031401f4115800e006c074809501b61344781826d0ad6081c0ae821f033e1eb4410811520ea096210fc09501d246e4781419f800e190c15689ad06a2208412c415d800e036c13682071e0615ac2b784d10a2a0c1c39b82590f3e031441085b11681048e003809501d2036c00d84d1024607740a28bfd02ba3c0c136864d0ade15ac10383070a2a453c39b82590f3e031424685b10559057609180e903ba00940ae417384122d520aec09504a2240a0a2c0db09a23e041028367049217143f286f88247025407480db003613440918f81144e08143a78367049204143f28e9282470514074809514ea089416c8aed159627745698edd075e2b940ae8f030482048a0aec5cf17a105164c8899312ee0ebc074809502ba0514856415d9322264c4bb83af01d2006c04a84d1040a08245fe8145167e3c0a0a2c241079d03a646c801b012a13440cf80e9040a271c534823f07c623bc038862513fe23da074c143033e233c0be88f50cd223640ae8e71117a0b641858701098e09c4144840302e6236409e8145055a173c074419f91b20a1410f821905b2067a10fc01b012a134410289c714d208fc1f18b7700e218944ff8b8a84330a14576419f82860a14576819f0e0a43bc5c6419f8d46067c4b741fd91062e2a0cfcfbb11b1060628a824682c718441af415d803602540aa8157117a271c4774143940e0a14447413390162e02091cacb13ba2bac3738af081ef23dc12e8b8681d32db414288ec81130ecc1d288ea807f2124005401b807e006c2fc851e80a313a4768403f807e006c02885f903fd014601f801b002a27a413f88f90636223a022c97d0e1d00fe00d85f9012a00fc7cb86c5021900fe0018095003617e402280510ace00840448ecd1c9a38fc3c38015067215d40748bc118ba08b46468c91007e20ca074c01b0bf20144178408989d2402476882f105f501460108045012a006c2fc84d11d9a0144274908f0a3a3b442f9812303b50146001800701d2025400a80510492159c00d85f90ce23ecc02284d10266139c0a180f708520a7c50e82930d4239bc4e28089174903de04a801b0bf203a409984e700a203dc0224143854a03da099cecd09a23b442f981b502470a6c5f340f7802a02543388e3f0cee0ce4026819f01ee28740b18007184e4314134904d043d03de338867711c603dc24f8261228903de003804d033e04cc13488b0811302244be40e984a2014604a8567003617e47668e4d008a09bc76884e709d2000c028843d000e005404a8ee7036606fc12c80c101be15d412d8293018e2ab401580e918fa31dc63a88b3189903a62c887c518c501460038015012a3b9c0d981bf0ace006c2fc826f1da2096406084e70372210c766861d0b3a08643b84045947a011452c80151136075c338801b14c2014488387010ef21b8c52a8397103a295a028c5f90d41011600a889b14a6033c2448a45003606040228a2d01ee24d2022c09514a6006c2fc8e3f148a005444d83a7019e075c49a86a100f205d47d18a5680370254268815d003610942b3866d0a22142c074889b148a075c022884d1f6601444d8909114a628f452c8489019e0e9c0c0893500f23e8c52b81570d023bc2022c007008a03a432f801b1136075c0ae84250a16144433680950ace13445128241082a092c1898b93147a26c452c8f250dde1bf418582d50c2103a6022815d003610942858511012a159c268827f0cbe03a451288bd0482092c16b8b93119e26c44788f250dde1bf418581d310f103a600d815d084a09fc46e80950ace3ecc02888eb2122048c0748fa30526)))) (q (q (q (ReplayFast.packedGroup 6 0x362a130c2c1059208fa12ec4e712fe146a0d6c25d035901de03b8c86818f0ad413080c71a090aa6598828b94e627b20c4c18916a227d42398b42831306246188b4684df2eb4328425f8b6a41ac42c84e71962097c26a40f7872e190431f80f684db139c2c9838512fe147212fc52f0709097600d8c12842719bc3f54045808a0bfa0e6c0251206056a0dec52b10ce20820cfc01b114d064e1068517101905ce23f8d8482c3122c2f28c2c80d701ac848415d82c22082017c02f153d02ae1408052805f02ac017858302ba2dac00a8173134a0b8448241738956262c05582e118a505ae2ac859e82bb000c75183a101b600540b58e3302ba155450a89270502167a0b5c25111c9057606d800303ba239406280c3016a38cc136864302ba3bdc230816b0ff2083c1a28b3c82d7073400a87fd08aa05e40c986a70dfe1f5c7548baa82bb036c719864303ba1332055c02f14a901d60e98157012e1a7c13887390e0210ac315830e805f2a7c11b80150b0605740178afb120900be54f858302ba1cec11b802f00ea05ac0b982d914ce02aa0b9c83b135105ae3348eed1d961d143a386a70ede05ac3e989a912b6249c4b682130aee40020b5c7470ede0b6405589df159a05ac8004075837a268a017c73b046e03ac3eb87010e0a1bf413886ad0dde12ac85988611346284c5d48b1b16862be476b8f5518c20124017813f00ea07920aec23712ba036c0ee82ef02ba092c0cf80af026212bc0b985c484930a9c033416b8a8205aa122c015004a019c28f420381b63c142e289f30406205211bc0db040a0ba42e280af04d904a6270828a800f001c09440c1800e0302070c00701c1021e00380868467001c17e4225800e0eea100c0070401087e00387ec8433001c2584215800e2e92104c0070815061e00381868407001c35941fd800e10520e7c007184d04c600381308393001c1f4418b800e062a0ddc0070649061600387ee82fb001c5ec4175800e1a2a0adc00717b905660038b9a828f001c5c14145800e293a0a1c0070b4101ae003806a8267001c4e44123800e27ba08dc0070da5045e00389e0822b001c42b410f800e16aa07bc0ef07b22442078c4f9060d037e003826b1391031e200830280bf07447a1403d815a17ac8a7866f03ba3d1c06e83b900be0e6429584a70c9215a42b68515007a0c1c10a885c815b1204101404983a6012204ac011029a28fa040c281105901c60c2832880af001c119401d801e007c01f401b80ae01c408a89dd15e2007487786fd0dde006a00ec01d002a0b54091401b80ae01c408a870515961ab43a6805700e20454578801d002a2bb44ee8081012a006c0be8f550e2a09045728f030c9a2b4c3ad914f15d501c60408057003a005408b8095015a01c406381c902fa037c5788aef1f7a2b9c30a8311090e176438286fd035a4014377858481bf020400e801500ae02b403880c70392045c00d8095040a037c37786fd06160b543a7814481bf007404a801b040a171432690ad048201c400a8057010202b4063817d05ee0a2417482cc818f045c00d8095140e282c4ee8a091402074c51382e5220e121c2ec89fd1f9a1bf2038c0ad0102007400d8095018e081485685c5162e2c4c4ff807105d21be2063c057159502b602b80ad0036025408d8aca815b037c04080ad00ae007400a81170036025406381d30616277437e8205081e1bbc18f90ac81d3090485f40c781be02040568057018e007206fc0570036025408d8af0818f05f400d809521de1c1437e874d0d5a1bbc38a8f5504823aec78190ad0c9a190c2b7820515de2b943618aeb13ae2ba41e49136815b006c04a82d5138e29d2040c057003a005408b801b012a248c4c98959132e289c1028115131242b44ca84890ab209044b486151eaa1bbc37886fd0eaa43bc2ec82d5138e263202bc01d00ae248c0e689970fa200544c981170036025412d8969018e265417781230fae1c1437e86ff0d5a1bbc056876f1eaa18dc1208213010207744c840c7802a264c15785db0f7e02b437e87d6815b1bbc04a8f5504823aec78189890aaa45e202bc095015a092c00d801d05b2005408b81d306161c04374827100ae055426882ef015e17140fb8209056e0c1c14482ad027a3a0a057c0250df102b604a801b003a015c78190ad015a145439b88e0815b0b6400e8015022e074c18587010dd2025485681f7056e0a2400d82071e0615ac2b7864901b605547b4805709a2031406182ef0a2a2d5409384290f490206177815c80af0b640e9801d002a045c04a830b0e021bf43bc86ef00ae42b4120868914122e3c7aa8b1680af0b6400e8155002a045c0e9830b0e021ba437f876f0e0a1ab437e81f70d1e0aec5048b8f0c6e001c42a82af012a005400d825b162e05f41098715170e2dbc0ee821f021e08dc040401d80ae007408b89a7028603a400d809505de236405788bd11ee0c4434786fd03ee3e5c05640af803a006c07488d905de015c10c828503f902b645e88cf11ee23d447585db0971015e00e80e905d2006a00ec01b012a13442b3825d00ae118400e8205048a0f8c3cc888d037206fc003850d0a26164c31185f304022f9200ec01b01ee19c404a805708c2051c00381330036092407b851304ba0edc338809517fa015c23085670aea087426880210a1a031c06f8259015a) (ReplayFast.packedGroup 6 0x19e00d801f020a0e3401280f100ce02bc07588a70389028e49882d91451019e00f90cf003e03fc01280f100ce00540f483a109f2041c2b483d7014642d408b85e31376189405e81f50f52069208bc21b002e3c8a051c1e90216028c0ac814502b6057c41040a381fe00940788067043a3d6c0f480af09f2193405180c50dbe086c08b906d07e22f4405e81f0822f19340f480ff014603c400a802500ce190c06286df02c604d2086c01513c60b644954107803e041207fc01f219e005428f84f91df207a414783e10ae503c600f80f10ad20412078c025002a1924321825d23721f7c07840af803e009400a91b712a202bc15e87df12a204142b48106815f009400a8951236e190c32680ae803f009400a81dd01fe07741dc8643002a007c0868257022e3c1408f8a630406129208fc0250233019c11f4117821a030c0628103003e07741dc84f90c9a009400a811f17a217ec28f835f232a3f4c11f825b040e045c2578118823f043408183b9003e009400a8067048a19ec2458a63022a096c152811783ba045c01781cf0b59045e1f8891d11c5043600f81dd0772190c3268025002a240c5319195015f019c308401f8c92190c326801504ba46e48a783b903ba005432184a5057a139c324825d160e045c081801f018a006408680af057d0436012801523720af4324864304ba45b427c83b903ba129408684e7160e045c08181bd11a202d4230821f02f2047c0ea8231130641cc490411f804a067a00fc015057a0094324864304ba45b427c84e7160e193408c8011003e062c4b28314822f13e40128015022d046600a8821022f240c8cf8572822b2d5c85a816502b90436321834d0692205400c84090b7e22ba07fd1b712a203fc3068066820f13e432191b703023a7a07fcad503522f42063c1c906da19bc08240418046031c020866d002a016c28585111dd6162c07f8a19062e0a7408381c90a720e2c51b85eb1c662bfa083c39f05f21c4207fc01500b6031c082858b1dd61444285810d01fe07f413689b1020a162c77580150d9211f433e8107006206cc7198f1c81ff00547f585eb01fe153417a8943006104360638eeb053a00542e7866d0c2226bc36485eb028d031e00182eb0082005402d850b0a223bac2c583df0c1a26c408a82a504a211f451280c70326043208ac60d07be000c17582a507e2005402d850b0cda17e40be841d1176409429d8a25021a075449f90c5228a1ee4484410d914e310207fc5110042094414b40b180361f2a020c01500822f8477580230b160a9405840418a16005402083b71339010628580ff002a016c0cb85170a223bac02080b10c1a0f7c21089b108f502c63368031016201b432381ba81ff00545ed81170cda03b44e9866104a203fc1968021002a016c011850b0a22424433e89b101620d2c086812308ee1834063820d0f1901060208ab081ff072413e40ed8c8e17a411940b18a22008c33680310c22028609988fc80bb0f6423d403780ba0e7a011c0370036008a01bc01b006d00ee67584051a8500de01b8cf50042368c2898575043a346401d8e491996135c56c84b50a4e14a435c8d951ace1cbc0588da506ca3684121832b1e7e36641f880a0816300846d1821d0a2600dc7248d1919962b64360832319ea047c1f884110292368201bccf51b1a346410e837907e223041fd81188047008c01b8114804702c401b80210a1a087400a805b047a010c8178da31a9e360c6c980ed0a4e14a46ca8d671cc6008c00c878120b1008e021812d01fe35dc0118d9881db15d46d18bc71a3102c601b85130042087400a805b0aea368c68c8bc70a46149c2948d951ace02c40768115854a08fa076c04314de217c03180fe81c334146e98cab1c1a34fc4fd816d09ba089a052c16d1ba5028621e83bc8107223c48788f2808b075417f4037806e1dec04185170a26331411d821d014a011201bc0a50106028428b8513198a008410e814b029a038447f81d520b20bfc6898d87198e35f420980371b0903860108258814b020c28b90e48107020c3bd80a10476008410e8575014a006c6658d191b461ddc6ca40a581da02941d580e081db006c44040e18aea229c0cc90c501da2b6435e86dd050e096c1ed40a59e2a0eac0cf40838042144c11d8517198a0284286808303ce0494070820504b20fc410e857520b20cbc05240e18042028412c823b0a2e143400a89ab1e2a052c0a685930b16260447f81852349020e1f8821d002a016c095811507ba04944d5814d053e038418e918701062602092cc951b860d4c1978dba822b005402d81e71e0a1594095806d2086007421440e1a18a0de412740a5914e0664862837919360f446ee40a1802a3ca472f80e103ce0fc405080a51dce08ec10e8eeb033e075430f40e18a2e144c66281150366045c09280a501c204ae14f8e6e824b00547944117802a1b2208ac0470a2e144c662850d002a016c08a81b7037204ac05184b714d600a439f8186822b011c00a805b028a045405080a5022e059c0704115828a1fc40968029167a39bc097811501ce04920f9ca4d0f95050e1548342823f3a7c6c641198a2e050c273902b06c2165c6cb8be3004208746ce8d7519e6137408f803b03e61ae408c828d1d3e08746c582b506ae0adc64283791b0208ec15887dc856f08f444042b58f8e)) (q (ReplayFast.packedGroup 6 0x154337832b0a1e091c265809b00fe00341e180af135e184408f884d01da28dc17c821a815f13a43ac804e813713a47148013015e21d203fc03909d2402411f405d807213a4195804f00aa38a4009828f1252453202ac00109d23bac1e3810501ba0154147865b0d0e46d202ac3c7020a019c0278039000213a419583f11c52004c804832f1dd6087428790a904b207f402a809b08ce03846d04055878e096480490b5020a087407585f906560fc4714802b001a0cbc20384f5069e0a8c51b8f3f0b2e10f402e805500fe033c43e80bc819f3adc26e82991a1101fe6eb8eb71a5501766a080551c22375468381291c11013e0278039800213a4714800f1dd600e40608cc5098613e402e88d51e45017627480390182164c4bf802309f633140008e29001e3bac14d82591ece2f9c1784039800213a4714800f1dd6096401c83df0b160bbc4a840398c923d9c01c84a111a9001662d8c890f6e31fa000c42709d20004195858f017638a4009811b10b22a0c21881070b5d0006274832b0b1e0cbc0008e290026046c00690091dd613f480980c109aa17a4496866f078e42d4077843700ba0952000c4e91c52004c08d88590656163c05d83f100560034804832f1dd600143d88a83084e10c47fa906b043a16bc2fc8a41020e404c84885e91d763fac1e380eb216a046407784370436017423382af019e31a417386ed0d361a14000807e820f041c179404f89d240245794005800a13a4714811b0656163c05d8eeb1506109c218906b0b5e013c083cfeb014b17ac04a404fa01238a4009832b078e42a4027846708f632aa002c4e91c52004c08d88590656163c05d83f1001a40247758107045a1ec4541842708623fd483585af0a5e08fc08f80eb21523c0c027821b0bd63fac233847b014a089c50884e1000a10fc6724107822e041a08dc58f0bc1041e274832b0b1e02ec1f88e29001a4024197810702361524360869b0f622a0c2138ff50b5e14bc11f8231044203ac08fc3c707863fac3378ebb0bd6078208dc58f043a088c32d8d4e822f1384083c58f0176369206fd04301be1942078cb2f13da11ac59b40e9a35e039e0af8a308183147401185188127027c2b1406589d246dc78c851880a3330c4334041808219c40118039000601bc0ff40418046000c020802100a2010400a809301ce019481e8030812700e404980230b11014600a8ee704b206cc0df80c08083010415680230006014401c84e7004606d2028c0410042008c01c856709d23bac0288ecd1086147412c82731f2e25fc0dc854d055a08a40d4840d08b1010601185670082038c08d801100323874716803081c7008c00140418046000c02040bd99d634f413b8d428083008c01c8567002a016c766804104e600c40df84e90e19010601180390ace3b4402882c7059219841488723008209443d040418522139c0118039069610e414f83eb070612fc0fa40398072010407485eb0b9e30b2020c50b0a22005402d856707be26c4303860d00720fc40108c23008219b42fc825904020a9400d80bc8073006c0718021184601042b3801500b6181c285802301e228941ef853b054a000c288866d17e622ec48b89b1040218342fc80391c3a09cc0dc813b0e4a3a7c0264039801a0cc4471803881e30bac07140778006099c03b40e38a16008c07485eb185a07f477387990542038a074c5110a16008c2b38a2503fa26bc1258b9281ab10dc21981652121033e00d8d128177178412f40ad804609b2054c16f1a75027e17289b8810b0b8c172894080eb37fc70283fd1a0100f64af8a328067248c01e80331402006c18c40538036360a019c03d006600f44f68053140a006c54d88a10ee60054447405380a619c400a888f13da00f4491801b010a0e9c4fe85650742066a029c01b007a248c172866503a60c3c4f6807513ba281c084883d111e0e8441781dd017600f44f68a0712460b9403a89dd0bea059c00d89c300a607dc5cb4075924627b401e82df00ea281c00d85db0c021dfc383844480eb00f43328015111e006c4b1403d813e00f424980750ee627b203ac0750079027e00a888f007a006c4f683b10f5101d600d87a8807b282400d8a05124600f400a888f13da01e4505807513fa0e9c06780231386197c1708c5880eb27b4491866f076e3dc42b281b10366407c1ce83330fc6006c011851113860b8403a8a010bd2072410c403d941228144918a07007a027c4f6888f140e19a417081d300361d740298283139e07dc7cb89fc813f19a449180a90e061d944f68551090227f201eca09140a270c07482ef0cde1f8c01e8a010bd21fac4bc84811dee143c28a80f1157a1984204809e807b00f41448923140e074c00d80ad13ba0b6422281170e020fdc37485550ab63f8406a89ce815b27b449181570cd219bc00d8027040a273c3b1910313f900f64f68a070cd2248c3f1801b05de041c16c89dd046e02b44e78a0102ae00f43b189fc820f281c49181d3003611143818765020e277408b801b07ee07ec2aa8321139d045e0ee83a11531041e491801b088a1c0437481d302aa0ae431b897907420fda074ca091386281c44789ed1416248c334801b020e273c074896313b9041e49180790d2903a6176801b040a009c14489e7061a1e6c37e89fd0dde03a413a40ff8036368a05ecb0119e9) (ReplayFast.packedGroup 6 0x67c1d0800b03aa2a541dc8b290abe005403b8b328017001c0ee80251205001e00d800b05aa001c0ee83b9004a005400f867b0a3e00041ef86070186031401888a700a205643fc805d17e607e46a74051804a0054003851f0cf60ee40ee800b003e140c1ef86070186031401881150002229c08182a701ae17e4252844f054a078c108403180d602341ac80d48017095c00d8051000e0ee401280010062002c45380250772001c02880010062005433d801f0cde28ac42689af06de02f2005c3b9004a0e8400a80eb1b0e21cc6bc84db0016011c594816b166500c604680310425014600a80070a3d002e6408c011af1001e0128249018a040c0ee8015008a13fc005800706be018c0434007803e0114005802522da031408181dd15aa1a440038087010611f2022c025047d001e24e801f004a3bac8b6810303ba0ee427f80451042001c0e7817d00c6139c09380ed0435011623a81dd030d002e1dc8025047e3c1400f8eeb22da0314061821d0206077402b80070852002c02880ef03ba005456a8bfd014e0112077c475030d021e04382ac81db330c0de409589d20252060c4e9018102a66cb80a9211e377a04cc0990da24262074c009025903967bc8e93043d035e1f884b7118102ee00d88c0814f00dc13140a59b2e213c42d40a189ce2bca04dc9bd0202254a041c0dd070900c627384fd0182146c2c580a10061019612c803d804224da017c083002a0ea2011c4e90135004e5958023005e065401e82ef008e00ac01788ed00462db41d9803d043a006c0098065029e2b92009c02f11da008c5b683b300262a7a017c02316da00bc1d28b59010a0292017c04703a600bc011810116d902960118b6d16d60ebc0524023804600f652a8b2b007a01f4023403d8036029a01cc023017500de01b802517c100de07280d7004a03a407680251cc609640d58f971ece25cc4bd8f230a7a00e401b866f1f5200f2076c0e5004a06ac0748f9704b2398c29b8f2281cb03942728b0681cb035c05d87b1047a1394847802507ae41ac81180391fd6263c07281b3073e03a61e1801b0112365a072cfeb131e084c3378ad515320f0c01b839f00b625cc7d4822508fa085419340d7804a224400d80d71b2d005e0068017041e070a070ce1b151e09e446b40dd8c32186c312402985ca014a005c029040e002a06bc025078d02ae17080aa80eb01d40c7408783da021a067c0151249029600d84688123006c1a1404592ae0112041c81b148901fe03f801505160ebc8c5407f80fe0ec4145407f8926020a025c5c70b9a151a023c0471322006c7e18eca808f25dc019804100fe006c4c988790766365c1e1801b132e01044c98f5f0122012c02389488123265c30a896880ff01fc042c02501ad01fe0208993003626242ac83a500ef108c0194065944e0f0c6cb404b8082264c00d815112d1011e38187650cd23fea021c3c71b2d01060118015009e024400d8c86807b0e1442686610bca411a015c02b0002423c716903d1d3e3bac00683f1007a2fe433789791532101c20881b31e9e18445e89013073a0104427818e808300040158b05011100f6775903d211e000401e866d0082006c42787a9132101061698890807b212c7168e9f0c221794052402b80020084532801b1b2e13b44488089160e10c43ed80648027075c080400f94360b944954009854a0a7c0218009008e038412c800f002614dc37c8f228027010c004823f00560814009801b17fa360a009c043001208fc02380e104b200ac1258205043a004c28a8625002624a400d81330482010c025800f001a04f42148feb007a2934072846708f21f344aa403d8e760bfc3ea80e903123a6c437402b8086002411f84ff043a006c025800d043639bc0f94009853e053402380e10096006c021800905f613fc0068f1d00823874737901300fe09644d080110056261406e8077007a3b0c10a866d091500f6643822f0a9500ae006801b0086012c5264009808e038412c82410036010c025802b0026003c006813d08520a7c15580ed1b06002400a851f02260e8485a84b3007a084c52640099ce2002404280cf097e227449c85f900f20012042c9411146021403c8c5b18fe07ac64440099232222403c82d9188e316c63f8c89001206ba067c0cf08e6225c49882d90cbe01e40e58c5b18fe32240bd8bee81db011c070800d0026003c2148259048204f44998a491382294451d81d3019d009e5d6802681c3006c02580e1015a08743e540e992ce0b6456440e189ca010c0568023047e2bcc272801b0086012c0068ff5149a229c14f834b12d503760218047216a0a7c39884b3145500f601e82170ffa11b477e40cf88e63a6a051c5e7014502f6074835c81130eb40448b61074e23d202cc3a1002a016406e82b2815f006c6cb406389ce030201bc063006d02b601087b0813713f4060404189ce010428d409589fe030203fcd131af221cc463405d80360b0c6c1405588ea03da027ce170526067449a4039898612ec060400180aa013c2c9858b004600e400084e91c52003c1958eeb008209647b38a93109a058404a4055809e162c01c800109d238a40078eeb015a010416e404f80ba013c02a866f09d20cac01c8e2900264024775850f048e132c04d807f015e077477b90a9039a06a438540af89d238a40098039009e))) (q (q (ReplayFast.packedGroup 6 0x2cdc0288031008d014604e89f9013e2c42018c031166d00e67aa906f0d1100c6184888300621bf2011c0010045009e01c81e7012a023c81e908f004e084c000805b0101009e01c81e71e0a13a40468095011e037c0138e550b4e10340288139001a0e1201cc00109d202340308039012a13fc0fe8eeb04b10186047809517a240f4156908f09d20234031806104c2019c7f5805a80c7023c04a8bd109fe028c05f80628147423c81e808f0103213c023401581020a1400a40a182821ac204fc6150f4501ce03980708047365c440809f004602844408d97013e0bbc04940a1910213a40158096813f364c1aa8c8680830104050409d80822cca034c04100d1019e02080668137010452e409780822bca049c0410601018e020806281230104536408f808205da02dc04100b50236020865a80af010402b408b80824032044c0412291021e020851e8093010402440178082005a008c0410021003e020800e810b01045d9408380822752040c041161101fe020881080fb0104407407780822a9a038c0cb01f901b62b4853e80d705a4009406185da0342010c2850595001e010801b000d00ee00d8eeb054a0a9c0304007800e00ea034c00701c1019e00380a4801b003406e4063800e022202ec0070f11016e003889080b30034214404f800e013a02bc0070f550146006885c809b001c0ef404b800e226a024c00711ad011600684d48087001c4524037800e22aa01ac007120100be00388988053001c4854025800e22da00bc0071125005600388ca8023001c489400f800e22d2006c05b000f00a401282490a6a00440068029004a0bac77580071c3e22c2003c025000e358c0074011802e00bc008400f802a003c59940178052001c15389790489003e01b801b00520b54334800f166e011c00b8033088a2cd48bf870100261de402a912f1659003e00d802905aa010c59b80471652111438286fd0daa1bec3568b2f0c26011c0e98837003600a416a8011004a03ac07880330ece1ed40bf84c103220dec05a8035024206b4007815303c9010e0428037966200a416a801100fe0242014c029008a00ac01b40298086012401480468093004400a8520808b00440218015001a222c4bb80c3018a012402290e505b2071c569404580920034775821d003601141f88450809300440218977003600bc1708142808b006c021818902e5010e0068045008607a40ee8025000e3bd43208f3d01861b7c07240458086077401280070116076c0ee80590021010e0298045000e25e4350403b9122010a01bc01b004a001c44040318dde2b247aa89da8033007c00c8031045a2302018c7171935007e0718036803300ec6984017800e25e2008c007015d003e003837704ca01c40888a94801b001c169400b8f4e15fa003c0070e76006400683a1001e01240058011002d00660058049001a0e8400c801f12810066005800f001a00941d08249013a00c456389bf046e068400c4031804a092400580070e7600341d080151e8a026c11b82db0031005e0188017164e3d144ba40319262007e7a28a5e802f005c4f590b908e2024c77e82371d29005e7a2891f217211c404f8efd046e09ec4a24011838200ca005c0070e76003c00680250742002c01990b908e20b5477e827b034e005c018823f0022251416c8a76802f0e84006800b006611c477e80070e76069c007827b0b0642e416a80490002009450f80a30bd6005c07381830bc60a4414f8821009a007c39188590f3d002e0078049001a00941d0800b13960bbc11f8011013a2762005c00f001a00941d0804b05aa0144018823f013a0044005895280a3012c16a800d001e01240008007004a0e843ff8217148617ac60d8081002e039c2f1818305120a4414f917710420134120872310b20962025c049001a0e8408e846f14c2012400082ef07cd003e024800d000e0e8400a8a5d0e76003c0188051009626f45ce8b0a80a3043485c404b802a42e423881a71001003e003873b0742005485d800f0096070400a89711e8a2c8a025c015137a3d145de404980920094037404985aa42ec006c00d000e296c0248281000e1cec1d0804705c2012c59880ab0e5a07dc7cb8aa48097001c0824011840e0042006c00d009600940038015158206940fa404b804a092200cc02503dd003601282ef22da08fc018800d036e06c40df806902b621dc257813100960ab2006c02500ce0bbc11f916d0a1e14540038011001a006406c820700da014406781590216019c0008007004a00540ba8137136211341c280d306d612dc4d1886d0461014601282ef047e0044036820700ce1454003801500a2096481182f280a3019c003801520b20bca008c031004a019c177823f22da143c28a821b01b6151c02585e500a2004414a82ad029626bc3d240518002009401f882100120132018c02505de08fc8b685150002001c00a85eb041600c2024c001000e009400a8851136a0124028823f00ae0b943dd8bb90bd6082c28a803181ce060c2ef8291104242a400f824d018e00c202bc00700a6014600a89b505de0ba45dc888316050126003873b002a001c50b8bbb136a297417090ef0dfa1bbc3808271169a14d403e80971762012458182eb1cde32fc5904031878a02ca00fc08f01d20132005c2d91509001e0038025215207741dc806b0002) (ReplayFast.packedGroup 5 0x2412c8011040e09ac134801d007e016409784af009a006c440849f00d50046003801f175e067a007c00b001e011c0b68052801f000410e800b003e08fc00787c7003633c2007c007055a007c8a2800703ce39bc00f80df0081002e01e80ff054a00ec153821d001e0004005400f803e000401e8cdb049e08e43848259111a3772006c01f190d001e000829f0542001a005c0bb06f1001e14d8007003622fc6254007803e326c3e48046800b08ac13f82810009000e530809b0096000c1d98a448007002c00380330096006c04d804703a63c1c38280fb01721fdc3f986fd0dde1a4c001825b0cd22914027800f00e2068c0e5813f01323efa003c04703a6006c025803301363c1c38286930e0209c4006883908d6004c52c805514ae291402780f9031a001a005c04703a6006c005809a8007026c023801b0096000c06681d31e0e1c143498a45001f0ecc02f400d8136296c025801114c1001e0e880791f49000e023800d000e009417280031446220c02982e90085003600380771552042454a4007800e2a9401b8077155600cc16786fd0dde000c5118691001a3d54543400d8006288c2878515008a2a5401b807715561e6c54e82cf0e0a1bec1d9828503ae09043108f11154600341b4806d0a82002a003caab150e0054007807d00fe001a00ac03700230764019400781063d641da80768007087403b8001006e075c54a83b3144601ec00d8aab00663d7c40388030016001c38086cb0006011c64182e10469001e1d9807b03ae19a47af85450a8611cc38286ff084603ec35686930ede18cc2ab80b7017201cc07e8627034616e40508190800b005c02486f702e100068478001054e00ac0204001804e40f48478323002200540028eeb000200b4010804d00b602a442780070046014a003c001211e001481e82ad0042016c42780071dd6409403a40238bf20abc1ae89f705ce06dc10486eb20ee199a010c011000a2f444d7903d055a19bc716810f109a2e22002ce9f00220bbc81e8eeb0536006c847802d0bf20fc40278004802b027400d8011004e40f4847801505aa0bbc0498021088a1c0c3b28023005e15745238eeb0052288407981fa805300047dc4023a11e009c45840218022423c81e8027002a0bbc4588932802b0bec00a823f1265005600d8230802313a4847809709d2022406080871dd6019417482410062008c0088bcd17e6022c07a8069012200e402b40118022011c014805d0e25004601384e901120b540458015132a3e5c13981550192008401480110c5e00d2014d08f00023c52010c02900420212011d08f004500c677580650482021c17482d50036)) (q (ReplayFast.packedGroup 2 0x400f806e8003002c000803b04b209040024001854a002c15380010011002e0038002801300648268d8c800f006c006800f0012001c0058253003e0042007c01f0002067c007401184de08fa004c0090002003e10e80b08013000400f800b001208fc003825104de067a004c00f05560004005801f047e) (ReplayFast.packedGroup 0 0x1b1a32001c05680070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27288 : (runProg 6 (evenMask 217) (s27288,get4 s27288 0) p27288).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h116
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27288 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4332 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z940,(R (R (R Z5159 u38 38) u78 78) u102 102),Z940,Z940⟩,⟨Z2154,(R (R Z6330 u44 44) u108 108),Z2154,Z2154⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7823 u44 44) u108 108),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z164,(R Z4747 u76 76),Z164,Z164⟩,⟨(R u32 Z1200 32),Z5440,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2401,(R Z6794 u88 88),Z2401,Z2401⟩,Z3345⟩,⟨⟨Z380,Z4881,Z380,Z380⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5645,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3616⟩,⟨⟨(R u15 Z634 15),(R (R Z5017 u76 76) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1998,(R (R Z5809 u38 38) u102 102),Z1998,Z1998⟩,⟨Z2883,(R Z7506 u88 88),Z2883,Z2883⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4432 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z972,(R Z5212 u100 100),Z972,Z972⟩,⟨(R Z2188 u108 108),(R (R Z6475 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3188⟩,⟨⟨(R u65 Z221 65),Z4781,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R Z5475 u38 38) u102 102),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R Z2501 u108 108),Z6854,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3434⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4911 u76 76) u78 78) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5702 u93 93),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R Z2699 u100 100) 116),(R Z7217 u82 82),(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,Z3666⟩,⟨⟨(R u15 Z731 15),(R (R Z5035 u76 76) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2030,(R Z5831 u126 126),Z2030,Z2030⟩,⟨(R u113 Z2940 113),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4584 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5255 u93 93),Z1023,Z1023⟩,⟨Z2318,(R (R Z6687 u44 44) u108 108),Z2318,Z2318⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4831,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1371,(R Z5505 u126 126),Z1371,Z1371⟩,⟨(R u113 Z2529 113),Z6920,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨Z466,(R (R Z4936 u76 76) u126 126),Z466,Z466⟩,⟨Z1785,(R (R Z5767 u100 100) u126 126),Z1785,Z1785⟩,⟨Z2753,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2753,Z2753⟩,Z3739⟩,⟨⟨(R u79 Z752 79),(R (R Z5063 u78 78) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5935 u44 44) u108 108),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R Z2989 u26 26),Z7653,(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R (R Z4050 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4659,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1141,Z1141⟩,⟨Z2348,(R Z6755 u82 82),Z2348,Z2348⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z341 79),(R Z4863 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u32 Z1411 32),(R (R Z5616 u100 100) u126 126),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2550 49),(R (R Z7017 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨(R u79 Z551 79),(R Z4988 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1893 u38 38),(R (R Z5793 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2834 127),(R (R Z7388 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3823⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5123 u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2116,(R Z6102 u82 82),Z2116,Z2116⟩,⟨(R u63 Z3036 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z4150 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4336 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R (R (R Z5163 u38 38) u78 78) u102 102),Z950,Z950⟩,⟨Z2168,(R Z6362 u88 88),Z2168,Z2168⟩,⟨(R u116 Z3108 116),(R (R Z7835 u44 44) u108 108),(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4751 u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1235,(R Z5447 u93 93),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6805 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨Z392,Z4891,Z392,Z392⟩,⟨(R u32 (R (R Z1628 u30 30) u31 31) 32),Z5650,(R u32 (R (R Z1628 u30 30) u31 31) 32),(R u32 (R (R Z1628 u30 30) u31 31) 32)⟩,⟨(R u113 Z2636 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨Z676,(R (R (R Z5021 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨Z2006,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2006,Z2006⟩,⟨Z2888,(R Z7511 u88 88),Z2888,Z2888⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4444,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z978,(R Z5235 u93 93),Z978,Z978⟩,⟨(R Z2212 u44 44),(R (R Z6582 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z232 65),(R Z4803 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1330 90),(R (R Z5479 u38 38) u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2505 u108 108),(R (R Z6869 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3454⟩,⟨⟨(R u65 Z434 65),(R (R Z4917 u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z5753 u38 38) u100 100) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z7231 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3683⟩,⟨⟨(R u15 Z737 15),(R (R Z5041 u76 76) u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2038,(R Z5849 u126 126),Z2038,Z2038⟩,⟨(R u113 Z2952 113),Z7576,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4004 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4600 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1052 86),(R Z5270 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2328,(R (R Z6726 u44 44) u108 108),Z2328,Z2328⟩,(R u127 Z3254 127)⟩,⟨⟨Z300,Z4835,Z300,Z300⟩,⟨Z1382,(R (R Z5588 u93 93) u100 100),Z1382,Z1382⟩,⟨(R u113 Z2533 113),(R Z6949 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3501⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4957 u38 38) u76 76) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1812 u100 100),(R Z5775 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7310 u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z759 15),(R Z5070 u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2083,(R Z5974 u88 88),Z2083,Z2083⟩,⟨(R u90 Z3001 90),Z7665,(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4694,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,Z5295,Z1167,Z1167⟩,⟨Z2355,(R Z6760 u82 82),Z2355,Z2355⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z349,(R (R Z4867 u100 100) u126 126),Z349,Z349⟩,⟨(R u90 Z1422 90),(R (R Z5620 u38 38) u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7043 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3575⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1911,(R (R Z5797 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R (R Z7429 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3831⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5135 u78 78) u93 93),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2131,(R (R Z6151 u44 44) u108 108),Z2131,Z2131⟩,⟨(R u127 Z3050 127),Z7768,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4176 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z5169 u78 78),Z961,Z961⟩,⟨Z2179,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2179,Z2179⟩,⟨(R Z3120 u108 108),(R (R Z7848 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4764 u78 78),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u90 Z1264 90),(R Z5452 u93 93),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6821,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3395⟩,⟨⟨Z401,(R Z4900 u126 126),Z401,Z401⟩,⟨Z1659,(R (R Z5670 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u116 Z2684 116),(R (R Z7202 u82 82) u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3637⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2016,Z5817,Z2016,Z2016⟩,⟨Z2899,(R Z7530 u88 88),Z2899,Z2899⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4477 u38 38) u93 93) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z987,Z5240,Z987,Z987⟩,⟨Z2235,(R (R Z6654 u44 44) u108 108),Z2235,Z2235⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z239 65),Z4807,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z5487 u126 126),Z1343,Z1343⟩,⟨(R u49 Z2514 49),Z6883,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R (R Z4925 u76 76) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1763 u102 102),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2732 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3701⟩,⟨⟨(R u79 Z743 79),(R Z5048 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2048,Z5857,Z2048,Z2048⟩,⟨(R u113 Z2958 113),(R (R Z7600 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4610 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5276 u100 100) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2338,Z6739,Z2338,Z2338⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z317 15),(R Z4841 u93 93),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1392,(R Z5596 u93 93),Z1392,Z1392⟩,⟨(R u113 Z2537 113),Z6973,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3524⟩,⟨⟨Z512,(R Z4964 u76 76),Z512,Z512⟩,⟨Z1819,(R (R Z5785 u100 100) u126 126),Z1819,Z1819⟩,⟨(R u86 Z2792 86),Z7333,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3764⟩,⟨⟨(R u15 Z763 15),(R Z5094 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2104,(R (R Z6010 u44 44) u108 108),Z2104,Z2104⟩,⟨(R u90 Z3011 90),Z7676,(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R (R (R Z4087 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4736 u76 76),Z141,Z141⟩,⟨(R Z1179 u88 88),Z5307,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2364,Z6769,Z2364,Z2364⟩,(R u127 Z3298 127)⟩,⟨⟨Z365,(R (R Z4871 u38 38) u102 102),Z365,Z365⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5624 u38 38) u102 102) u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2594,(R Z7085 u88 88),Z2594,Z2594⟩,Z3591⟩,⟨⟨(R Z587 u44 44),(R (R Z4999 u76 76) u93 93),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1919 u102 102),(R (R (R Z5801 u38 38) u102 102) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7482 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3848⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R Z5150 u78 78) u100 100),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2136,(R Z6195 u82 82),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R (R Z7787 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4216 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4363,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,(R Z5188 u78 78),Z967,Z967⟩,⟨(R Z2184 u108 108),(R (R Z6430 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z200 1),(R Z4774 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u93 93),(R Z5470 u100 100),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2478,Z6828,Z2478,Z2478⟩,Z3417⟩,⟨⟨(R Z405 u88 88),(R (R Z4904 u76 76) u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R Z2694 u100 100) 116),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,Z3654⟩,⟨⟨(R u15 Z726 15),(R Z5030 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2025,(R Z5827 u126 126),Z2025,Z2025⟩,⟨(R u49 Z2920 49),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1005 116),(R Z5246 u126 126),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨(R Z2240 u108 108),(R (R Z6676 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u63 Z3242 63)⟩,⟨⟨Z258,(R Z4812 u126 126),Z258,Z258⟩,⟨(R Z1364 u31 31),Z5497,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z6903 u82 82) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R u65 Z452 65),(R Z4930 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1772,(R Z5761 u100 100),Z1772,Z1772⟩,⟨(R u113 Z2743 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3716⟩,⟨⟨(R u79 Z748 79),(R (R Z5053 u76 76) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2065,Z5869,Z2065,Z2065⟩,⟨Z2971,Z7645,Z2971,Z2971⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4628,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R Z5280 u38 38) u102 102),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2343,(R Z6749 u82 82),Z2343,Z2343⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z331 79),(R Z4847 u93 93),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 Z1400 32),(R Z5611 u100 100),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2546 49),Z6981,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3545⟩,⟨⟨(R u15 Z529 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5789 u38 38) u102 102),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 Z2814 63),(R (R Z7357 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3810⟩,⟨⟨(R u15 Z767 15),(R (R Z5101 u78 78) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2110,Z6062,Z2110,Z2110⟩,⟨(R u63 Z3024 63),(R (R Z7736 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4106 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4742 u38 38) u76 76) u102 102),Z159,Z159⟩,⟨(R u32 Z1190 32),(R Z5433 u100 100),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R (R Z2397 u78 78) u126 126),(R (R Z6788 u44 44) u108 108),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,Z3324⟩,⟨⟨Z376,(R (R (R Z4875 u38 38) u102 102) u126 126),Z376,Z376⟩,⟨(R (R Z1469 u30 30) u31 31),Z5634,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z7113 u44 44) u108 108),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3596⟩,⟨⟨Z618,(R (R Z5013 u76 76) u100 100),Z618,Z618⟩,⟨Z1978,(R (R Z5805 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2875,(R Z7502 u88 88),Z2875,Z2875⟩,Z3860⟩,⟨⟨Z922,(R (R Z5155 u78 78) u100 100),Z922,Z922⟩,⟨Z2144,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2144,Z2144⟩,⟨Z3071,(R (R Z7803 u44 44) u108 108),Z3071,Z3071⟩,(R (R Z4220 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4333 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z941,(R (R (R Z5160 u38 38) u78 78) u102 102),Z941,Z941⟩,⟨Z2155,(R (R Z6331 u44 44) u108 108),Z2155,Z2155⟩,⟨(R (R Z3097 u44 44) u52 52),(R (R Z7825 u44 44) u108 108),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨Z165,(R Z4748 u76 76),Z165,Z165⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6796 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3352⟩,⟨⟨Z383,(R Z4882 u126 126),Z383,Z383⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5647,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z7158 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3617⟩,⟨⟨(R u79 Z657 79),(R (R Z5018 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2001,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2001,Z2001⟩,⟨(R Z2884 u52 52),(R (R (R Z7507 u44 44) u88 88) u108 108),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4433 u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,(R (R Z5213 u38 38) u102 102),Z973,Z973⟩,⟨Z2189,(R (R Z6476 u44 44) u108 108),Z2189,Z2189⟩,Z3194⟩,⟨⟨(R u65 Z225 65),(R Z4783 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1324 90),(R (R Z5476 u38 38) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2502 u108 108),(R (R Z6858 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3437⟩,⟨⟨(R u1 Z420 1),(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1712,(R Z5705 u93 93),Z1712,Z1712⟩,⟨Z2700,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2700,Z2700⟩,Z3668⟩,⟨⟨(R u15 Z732 15),(R Z5038 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2035,Z5833,Z2035,Z2035⟩,⟨(R u113 Z2943 113),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4594 u38 38) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,(R (R Z5257 u93 93) u126 126),Z1037,Z1037⟩,⟨Z2319,Z6713,Z2319,Z2319⟩,(R u127 Z3250 127)⟩,⟨⟨(R u86 Z276 86),Z4832,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R u113 Z2530 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨Z470,(R Z4953 u76 76),Z470,Z470⟩,⟨Z1788,(R Z5770 u100 100),Z1788,Z1788⟩,⟨Z2755,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2755,Z2755⟩,Z3756⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5064 u38 38) u78 78) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5958,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R Z2990 u26 26),(R (R Z7655 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4660,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1142,Z5288,Z1142,Z1142⟩,⟨Z2349,(R Z6756 u82 82),Z2349,Z2349⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z343 79),(R Z4864 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u32 Z1412 32),(R (R Z5617 u38 38) u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2551 49),(R (R Z7027 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3555⟩,⟨⟨(R u79 Z555 79),(R Z4989 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1894 u38 38),(R (R Z5794 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2837 127),(R (R Z7390 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R Z6114 u88 88),Z2121,Z2121⟩,⟨(R u63 Z3037 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R (R Z4154 u38 38) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4340,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z951,(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),Z951,Z951⟩,⟨Z2169,(R Z6366 u88 88),Z2169,Z2169⟩,⟨Z3110,(R (R Z7836 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4755 u78 78),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1247,(R Z5448 u93 93),Z1247,Z1247⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6813 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3376⟩,⟨⟨Z394,Z4892,Z394,Z394⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R Z5651 u126 126),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u116 Z2678 116),(R Z7178 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3632⟩,⟨⟨Z682,(R (R (R Z5022 u38 38) u76 76) u102 102),Z682,Z682⟩,⟨Z2007,(R (R Z5814 u38 38) u102 102),Z2007,Z2007⟩,⟨(R u116 Z2891 116),(R Z7525 u88 88),(R u116 Z2891 116),(R u116 Z2891 116)⟩,Z3876⟩⟩,⟨⟨⟨Z35,Z4454,Z35,Z35⟩,⟨Z981,(R Z5237 u100 100),Z981,Z981⟩,⟨(R Z2214 u44 44),(R (R Z6583 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z4804 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z5480 u38 38) u102 102) u126 126),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u49 Z2509 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3455⟩,⟨⟨(R u65 Z437 65),(R (R Z4918 u76 76) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R Z5754 u38 38) u100 100) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2719 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨(R u15 Z739 15),(R Z5043 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2039,(R Z5851 u126 126),Z2039,Z2039⟩,⟨(R u113 Z2953 113),Z7589,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4012 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4602 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),(R Z5273 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2329,(R Z6731 u82 82),Z2329,Z2329⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z305 15),Z4836,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1388,(R (R (R Z5589 u38 38) u93 93) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2534 113),(R (R (R Z6954 u44 44) u88 88) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨(R u90 Z495 90),(R Z4958 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1813 u100 100),(R (R Z5778 u100 100) u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7313 u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3761⟩,⟨⟨(R u15 Z760 15),(R (R Z5072 u78 78) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨Z3005,(R (R Z7668 u44 44) u108 108),Z3005,Z3005⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4710,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5296,Z1168,Z1168⟩,⟨Z2358,(R Z6762 u82 82),Z2358,Z2358⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z353,(R (R Z4868 u38 38) u102 102),Z353,Z353⟩,⟨(R u90 Z1424 90),(R (R Z5621 u38 38) u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2572 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3585⟩,⟨⟨Z568,(R (R Z4994 u76 76) u93 93),Z568,Z568⟩,⟨Z1912,(R (R Z5798 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R (R Z7448 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5136 u78 78) u93 93),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2133,(R (R Z6178 u82 82) u88 88),Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R (R Z7771 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4360,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z964,(R Z5174 u78 78),Z964,Z964⟩,⟨Z2180,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2180,Z2180⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4765 u78 78),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u90 Z1265 90),(R (R Z5453 u93 93) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2454,Z6823,Z2454,Z2454⟩,Z3397⟩,⟨⟨(R Z402 u88 88),Z4901,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5674 u38 38) u93 93) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 Z2686 116),(R (R Z7203 u82 82) u88 88),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3639⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2019,Z5824,Z2019,Z2019⟩,⟨(R u116 Z2902 116),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4478 u38 38) u93 93) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u52 52),Z5243,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨(R Z2236 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u63 Z3238 63)⟩,⟨⟨Z244,Z4809,Z244,Z244⟩,⟨Z1344,Z5490,Z1344,Z1344⟩,⟨(R u49 Z2515 49),(R Z6884 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨(R u65 Z447 65),(R (R Z4927 u76 76) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z7255 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3703⟩,⟨⟨(R u79 Z744 79),(R Z5049 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2049,Z5860,Z2049,Z2049⟩,⟨Z2961,(R (R Z7613 u44 44) u108 108),Z2961,Z2961⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4613 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5277 u38 38) u102 102),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2339,Z6740,Z2339,Z2339⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z318 15),(R Z4843 u93 93),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1393,(R (R (R Z5608 u38 38) u100 100) u102 102),Z1393,Z1393⟩,⟨(R u113 Z2538 113),Z6975,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3525⟩,⟨⟨(R u15 Z517 15),(R (R Z4965 u76 76) u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1822,(R Z5786 u100 100),Z1822,Z1822⟩,⟨(R (R Z2800 u102 102) u126 126),Z7334,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,Z3765⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5098 u78 78),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2107,(R (R Z6011 u44 44) u108 108),Z2107,Z2107⟩,⟨(R Z3012 u126 126),(R (R Z7678 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨Z147,(R Z4738 u76 76),Z147,Z147⟩,⟨(R Z1180 u88 88),(R Z5309 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2367,(R (R Z6774 u44 44) u108 108),Z2367,Z2367⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨Z366,(R (R Z4872 u38 38) u102 102),Z366,Z366⟩,⟨Z1464,Z5626,Z1464,Z1464⟩,⟨(R u49 Z2607 49),(R Z7089 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3593⟩,⟨⟨(R Z588 u44 44),(R (R Z5000 u76 76) u93 93),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1920 u102 102),(R (R Z5802 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2855,(R Z7491 u88 88),Z2855,Z2855⟩,Z3849⟩,⟨⟨(R Z887 u22 22),(R (R Z5151 u78 78) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2141,(R Z6198 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4217 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4364,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R Z5190 u78 78),Z969,Z969⟩,⟨(R Z2185 u108 108),(R (R Z6431 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z201 1),(R (R Z4775 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5471 u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R Z2479 u44 44),(R (R Z6843 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3418⟩,⟨⟨(R u1 Z408 1),(R (R Z4906 u76 76) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5689 u93 93),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R (R Z7211 u82 82) u88 88),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,Z3656⟩,⟨⟨(R u15 Z727 15),(R Z5031 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2027,Z5828,Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R Z7553 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4568 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1006 116),(R (R Z5248 u93 93) u100 100),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2241,(R (R Z6682 u44 44) u108 108),Z2241,Z2241⟩,(R u63 Z3244 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4826 u93 93),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1366 u31 31),Z5501,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2526 113),(R Z6905 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨Z455,(R Z4933 u76 76),Z455,Z455⟩,⟨Z1773,(R Z5763 u100 100),Z1773,Z1773⟩,⟨(R u113 Z2744 113),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3719⟩,⟨⟨(R u79 Z749 79),(R Z5054 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2066,(R Z5870 u126 126),Z2066,Z2066⟩,⟨Z2976,(R (R Z7647 u44 44) u108 108),Z2976,Z2976⟩,Z4044⟩⟩,⟨⟨⟨Z113,Z4644,Z113,Z113⟩,⟨Z1129,(R (R Z5281 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2344,(R (R Z6750 u82 82) u88 88),Z2344,Z2344⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z4848 u93 93) u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u32 Z1401 32),(R Z5613 u100 100),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2547 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3546⟩,⟨⟨(R u15 Z530 15),(R Z4984 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5790 u38 38) u102 102),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u63 Z2815 63),Z7361,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3813⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R (R Z5117 u78 78) u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2112,Z6066,Z2112,Z2112⟩,⟨(R u63 Z3025 63),Z7740,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4114 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4743 u76 76),Z160,Z160⟩,⟨(R u32 Z1191 32),(R (R Z5434 u38 38) u102 102),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6791,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,Z3325⟩,⟨⟨Z377,Z4877,Z377,Z377⟩,⟨(R (R Z1470 u30 30) u31 31),Z5635,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z7132 u44 44) u108 108),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3613⟩,⟨⟨(R u15 Z619 15),(R (R Z5014 u76 76) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1981,(R (R (R Z5806 u38 38) u102 102) u126 126),Z1981,Z1981⟩,⟨(R Z2880 u52 52),(R Z7503 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3861⟩,⟨⟨Z936,(R (R (R Z5156 u78 78) u100 100) u126 126),Z936,Z936⟩,⟨Z2145,(R Z6230 u82 82),Z2145,Z2145⟩,⟨(R Z3093 u52 52),(R (R Z7808 u44 44) u108 108),(R Z3093 u52 52),(R Z3093 u52 52)⟩,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4334 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,(R (R (R Z5161 u38 38) u78 78) u102 102),Z948,Z948⟩,⟨Z2156,(R Z6350 u88 88),Z2156,Z2156⟩,⟨(R u116 Z3099 116),(R (R Z7826 u44 44) u108 108),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z173,(R Z4749 u76 76),Z173,Z173⟩,⟨(R u32 Z1202 32),(R Z5442 u126 126),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6800 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨Z386,Z4884,Z386,Z386⟩,⟨(R u32 Z1623 32),Z5648,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2634 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩,⟨⟨(R u79 Z659 79),(R (R Z5019 u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2002,(R (R Z5811 u38 38) u102 102),Z2002,Z2002⟩,⟨(R Z2885 u52 52),(R Z7508 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4434 u38 38) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z5215,Z975,Z975⟩,⟨Z2203,(R (R Z6550 u44 44) u108 108),Z2203,Z2203⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z226 65),Z4800,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5477 u38 38) u102 102),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2503 u108 108),Z6861,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3451⟩,⟨⟨(R u1 Z424 1),(R (R Z4913 u76 76) u78 78),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1735 u38 38),(R (R Z5706 u93 93) u126 126),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2705 49),(R Z7228 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3670⟩,⟨⟨(R u15 Z734 15),(R Z5039 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2036,Z5843,Z2036,Z2036⟩,⟨(R u113 Z2946 113),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4596 u38 38) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z5268 u38 38) u100 100) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R Z6714 u82 82),Z2326,Z2326⟩,(R u127 Z3252 127)⟩,⟨⟨(R u86 Z285 86),Z4833,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1376,(R Z5507 u126 126),Z1376,Z1376⟩,⟨(R u113 Z2531 113),(R (R Z6941 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨Z472,(R (R Z4954 u76 76) u93 93),Z472,Z472⟩,⟨Z1808,(R Z5772 u100 100),Z1808,Z1808⟩,⟨Z2764,(R Z7292 u82 82),Z2764,Z2764⟩,Z3758⟩,⟨⟨(R u79 Z757 79),(R Z5066 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2081 u100 100),Z5959,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2994,Z7658,Z2994,Z2994⟩,(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4672 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1153 u31 31),Z5289,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2351,(R Z6757 u82 82),Z2351,Z2351⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u79 Z344 79),(R Z4865 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u32 Z1413 32),(R (R Z5618 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7033,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3560⟩,⟨⟨(R u79 Z556 79),(R (R Z4990 u76 76) u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1896 u38 38),(R (R (R Z5795 u38 38) u102 102) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7399 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5125 u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2125,Z6130,Z2125,Z2125⟩,⟨(R u127 Z3045 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4164 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4348,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z952,(R Z5166 u78 78),Z952,Z952⟩,⟨Z2170,(R Z6374 u88 88),Z2170,Z2170⟩,⟨(R u116 Z3112 116),(R (R Z7844 u44 44) u108 108),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4758 u78 78) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1259 u26 26),(R Z5450 u93 93),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6819,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩,⟨⟨Z397,Z4898,Z397,Z397⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),(R Z5652 u126 126),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u116 Z2680 116),(R Z7181 u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3633⟩,⟨⟨Z689,(R (R (R Z5023 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨Z2009,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2009,Z2009⟩,⟨(R u116 Z2896 116),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4462,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R (R Z5238 u38 38) u102 102),Z982,Z982⟩,⟨Z2229,(R (R Z6610 u44 44) u108 108),Z2229,Z2229⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z237 65),Z4805,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5484,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u49 Z2510 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3456⟩,⟨⟨(R u65 Z440 65),(R (R Z4919 u76 76) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5755 u38 38) u100 100) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),(R Z7236 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5044 u76 76),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R (R Z7592 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4606 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1059 86),(R Z5274 u100 100),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2330,Z6733,Z2330,Z2330⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z308 15),(R Z4837 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1389,(R Z5591 u93 93),Z1389,Z1389⟩,⟨(R u113 Z2535 113),Z6961,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R u90 Z505 90),(R Z4962 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1814 u100 100),(R Z5783 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7314 u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3762⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z5092 u78 78) u100 100),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2086,Z5990,Z2086,Z2086⟩,⟨(R u90 Z3006 90),Z7672,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4714,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1176 u88 88),(R Z5297 u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,(R Z6765 u88 88),Z2360,Z2360⟩,(R u127 Z3295 127)⟩,⟨⟨Z356,(R (R Z4869 u38 38) u102 102),Z356,Z356⟩,⟨Z1429,(R (R Z5622 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2573 113),(R Z7054 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3586⟩,⟨⟨Z579,(R (R Z4995 u76 76) u93 93),Z579,Z579⟩,⟨Z1913,(R (R Z5799 u38 38) u102 102),Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R (R Z7469 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5148 u38 38) u78 78) u100 100) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2134,(R Z6186 u82 82),Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R (R Z7777 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4206 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4361,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z965,(R Z5175 u78 78),Z965,Z965⟩,⟨Z2181,(R Z6386 u88 88),Z2181,Z2181⟩,(R u63 Z3128 63)⟩,⟨⟨Z194,(R Z4766 u78 78),Z194,Z194⟩,⟨(R u90 Z1271 90),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2476 u44 44),(R (R Z6824 u44 44) u108 108),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3399⟩,⟨⟨(R Z403 u88 88),(R Z4902 u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5677 u38 38) u93 93) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2688 116),(R (R Z7205 u82 82) u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3641⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2022,Z5825,Z2022,Z2022⟩,⟨(R Z2909 u88 88),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z996 u52 52),Z5244,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R Z2237 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3239 63)⟩,⟨⟨Z247,Z4810,Z247,Z247⟩,⟨Z1361,Z5491,Z1361,Z1361⟩,⟨(R u49 Z2518 49),(R Z6887 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1770,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2738 113),(R Z7256 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3704⟩,⟨⟨(R u79 Z745 79),(R Z5051 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2050,Z5864,Z2050,Z2050⟩,⟨Z2965,Z7643,Z2965,Z2965⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4615 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1112 86),(R (R Z5278 u38 38) u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2340,(R (R Z6743 u44 44) u108 108),Z2340,Z2340⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z320 15),(R Z4845 u93 93),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R Z5609 u100 100),Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u15 Z518 15),(R (R Z4979 u76 76) u93 93),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1825,(R (R Z5787 u100 100) u126 126),Z1825,Z1825⟩,⟨Z2806,Z7336,Z2806,Z2806⟩,Z3773⟩,⟨⟨(R u15 Z765 15),(R Z5099 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2108,(R Z6034 u82 82),Z2108,Z2108⟩,⟨Z3018,(R (R Z7680 u44 44) u108 108),Z3018,Z3018⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨Z150,(R (R Z4739 u76 76) u93 93),Z150,Z150⟩,⟨Z1181,(R Z5311 u126 126),Z1181,Z1181⟩,⟨Z2375,Z6783,Z2375,Z2375⟩,Z3317⟩,⟨⟨Z369,(R (R Z4873 u38 38) u102 102),Z369,Z369⟩,⟨Z1465,Z5628,Z1465,Z1465⟩,⟨(R u49 Z2609 49),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3594⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5001 u76 76) u93 93) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1922 u102 102),(R (R Z5803 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,(R Z7495 u88 88),Z2859,Z2859⟩,Z3854⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5153 u78 78) u100 100),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2142,(R Z6207 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R (R Z7790 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4218 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4366 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R Z5191 u78 78) u126 126),Z970,Z970⟩,⟨(R Z2186 u108 108),Z6467,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3175 u93 93) u126 126)⟩,⟨⟨(R u1 Z207 1),Z4777,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1318 90),(R (R Z5473 u38 38) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2494,Z6848,Z2494,Z2494⟩,Z3420⟩,⟨⟨(R u1 Z411 1),(R (R Z4908 u76 76) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5699 u93 93),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z7213 u82 82) u88 88),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3661⟩,⟨⟨(R u15 Z728 15),(R Z5032 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2028,Z5829,Z2028,Z2028⟩,⟨(R u49 Z2927 49),(R Z7555 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z3939 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4570 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1016 116),(R (R (R Z5249 u38 38) u93 93) u102 102),(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2295,(R (R Z6683 u44 44) u108 108),Z2295,Z2295⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4829 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1369,Z5503,Z1369,Z1369⟩,⟨(R u113 Z2527 113),(R Z6907 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨Z459,(R Z4934 u76 76),Z459,Z459⟩,⟨Z1774,(R Z5764 u100 100),Z1774,Z1774⟩,⟨(R u113 Z2745 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3733⟩,⟨⟨(R u79 Z750 79),(R (R Z5055 u76 76) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2076,(R Z5872 u126 126),Z2076,Z2076⟩,⟨Z2977,Z7650,Z2977,Z2977⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1130,(R (R Z5282 u38 38) u102 102),Z1130,Z1130⟩,⟨Z2345,(R Z6752 u82 82),Z2345,Z2345⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1402,(R Z5614 u100 100),Z1402,Z1402⟩,⟨(R u49 Z2548 49),Z6999,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3547⟩,⟨⟨(R u15 Z531 15),(R Z4986 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1891,(R (R Z5791 u38 38) u102 102),Z1891,Z1891⟩,⟨(R u63 Z2824 63),(R (R Z7365 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3814⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2113,(R (R Z6082 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u63 Z3031 63),(R (R Z7743 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4745 u76 76),Z161,Z161⟩,⟨Z1192,Z5435,Z1192,Z1192⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6792,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,Z3326⟩,⟨⟨Z378,Z4878,Z378,Z378⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5637 u126 126),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R (R Z7140 u44 44) u108 108),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R (R Z5015 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1989,(R (R Z5807 u38 38) u102 102),Z1989,Z1989⟩,⟨(R Z2881 u52 52),(R Z7504 u88 88),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3863⟩,⟨⟨Z937,(R (R (R Z5157 u38 38) u78 78) u102 102),Z937,Z937⟩,⟨Z2146,(R (R Z6274 u44 44) u108 108),Z2146,Z2146⟩,⟨(R Z3094 u44 44),(R (R Z7811 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4335 u38 38) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z949,(R (R (R Z5162 u38 38) u78 78) u102 102),Z949,Z949⟩,⟨Z2167,(R Z6354 u88 88),Z2167,Z2167⟩,⟨(R u116 Z3106 116),(R (R Z7833 u44 44) u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z179,(R (R Z4750 u76 76) u126 126),Z179,Z179⟩,⟨(R Z1205 u22 22),(R (R (R Z5445 u38 38) u93 93) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨Z390,Z4886,Z390,Z390⟩,⟨(R u32 Z1624 32),(R Z5649 u126 126),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2635 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R (R (R Z5020 u76 76) u100 100) u126 126),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2004,(R (R Z5812 u38 38) u102 102),Z2004,Z2004⟩,⟨(R u116 Z2886 116),(R Z7510 u88 88),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4435 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,(R Z5221 u126 126),Z976,Z976⟩,⟨Z2204,(R (R Z6551 u44 44) u108 108),Z2204,Z2204⟩,(R Z3200 u30 30)⟩,⟨⟨(R u65 Z227 65),(R Z4801 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R Z5478 u38 38) u102 102),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2504,(R (R Z6864 u44 44) u108 108),Z2504,Z2504⟩,Z3452⟩,⟨⟨(R u1 Z426 1),(R (R Z4914 u76 76) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1736,(R (R Z5707 u93 93) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2706 49),(R Z7229 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨(R u15 Z735 15),(R Z5040 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2037,Z5847,Z2037,Z2037⟩,⟨(R u113 Z2947 113),(R Z7563 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4000⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4598 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),(R Z5269 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2327,(R Z6717 u88 88),Z2327,Z2327⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4834,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1381,(R Z5508 u126 126),Z1381,Z1381⟩,⟨(R u113 Z2532 113),(R Z6947 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R Z483 u26 26),(R (R Z4956 u76 76) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1809,(R (R Z5773 u100 100) u126 126),Z1809,Z1809⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7308 u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3759⟩,⟨⟨Z758,(R Z5069 u78 78),Z758,Z758⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5962 u82 82),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u90 Z2995 90),(R (R Z7662 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1154 u31 31),Z5294,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2352,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2352,Z2352⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z346 79),(R Z4866 u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1418 u26 26),(R (R Z5619 u38 38) u102 102),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z7039 u82 82) u88 88),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3572⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4992 u76 76) u93 93) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1897,(R (R Z5796 u38 38) u102 102),Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2130,(R (R Z6150 u44 44) u108 108),Z2130,Z2130⟩,⟨(R u127 Z3049 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R Z5168 u78 78),Z960,Z960⟩,⟨Z2171,(R Z6378 u88 88),Z2171,Z2171⟩,⟨(R u116 Z3115 116),(R (R Z7845 u44 44) u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4759 u38 38) u78 78) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1260 u26 26),(R Z5451 u93 93),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6820,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩,⟨⟨(R Z400 u88 88),Z4899,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R (R (R Z5663 u38 38) u93 93) u100 100) u102 102),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u116 Z2682 116),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3635⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2015,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2015,Z2015⟩,⟨(R u116 Z2897 116),(R Z7527 u88 88),(R u116 Z2897 116),(R u116 Z2897 116)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,Z5239,Z984,Z984⟩,⟨Z2230,(R (R Z6611 u44 44) u108 108),Z2230,Z2230⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z238 65),Z4806,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,Z5486,Z1341,Z1341⟩,⟨(R u49 Z2511 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3458⟩,⟨⟨(R u65 Z441 65),(R Z4924 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5756 u38 38) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2731 113),(R Z7248 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R u79 Z742 79),(R Z5047 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2047,Z5855,Z2047,Z2047⟩,⟨(R u113 Z2956 113),Z7595,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4018⟩⟩,⟨⟨⟨Z88,(R (R Z4608 u38 38) u102 102),Z88,Z88⟩,⟨(R Z1075 u93 93),(R Z5275 u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2331,Z6735,Z2331,Z2331⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1390,(R Z5595 u93 93),Z1390,Z1390⟩,⟨(R u113 Z2536 113),Z6972,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3519⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4963 u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R Z1815 u100 100),(R Z5784 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u86 Z2783 86),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3763⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2087,Z6006,Z2087,Z2087⟩,⟨(R u90 Z3007 90),(R (R Z7673 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R (R (R Z4085 u38 38) u76 76) u102 102)⟩⟩,⟨⟨⟨Z139,(R (R Z4733 u76 76) u78 78),Z139,Z139⟩,⟨(R Z1177 u88 88),Z5305,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,Z6767,Z2361,Z2361⟩,(R u127 Z3296 127)⟩,⟨⟨Z359,(R (R Z4870 u38 38) u102 102),Z359,Z359⟩,⟨(R u90 Z1435 90),(R (R Z5623 u38 38) u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2575 113),(R (R Z7077 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨Z586,(R (R Z4998 u76 76) u93 93),Z586,Z586⟩,⟨(R Z1918 u102 102),(R (R Z5800 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),(R (R Z7479 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3847⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R Z5149 u78 78) u100 100),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R (R Z7782 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4214 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4362,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z966,(R Z5187 u78 78),Z966,Z966⟩,⟨(R Z2183 u108 108),(R Z6398 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z195 1),(R Z4772 u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1277,(R Z5469 u100 100),Z1277,Z1277⟩,⟨(R Z2477 u44 44),Z6827,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3412⟩,⟨⟨(R Z404 u88 88),(R Z4903 u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5678 u38 38) u93 93) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 Z2691 116),(R (R Z7208 u82 82) u88 88),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3642⟩,⟨⟨(R Z697 u30 30),(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2024,Z5826,Z2024,Z2024⟩,⟨Z2912,(R (R (R Z7547 u44 44) u88 88) u108 108),Z2912,Z2912⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,Z5245,Z1004,Z1004⟩,⟨(R Z2238 u108 108),(R (R Z6675 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨Z249,Z4811,Z249,Z249⟩,⟨(R Z1362 u31 31),Z5496,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2524 49),Z6891,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u65 Z450 65),(R Z4929 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1771,(R (R (R (R Z5760 u38 38) u100 100) u102 102) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2739 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3706⟩,⟨⟨(R u79 Z747 79),(R Z5052 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2064,Z5866,Z2064,Z2064⟩,⟨Z2966,Z7644,Z2966,Z2966⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4618 u38 38) u102 102) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5279 u38 38) u102 102),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2342,Z6746,Z2342,Z2342⟩,Z3264⟩,⟨⟨(R u79 Z328 79),(R Z4846 u93 93),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 Z1399 32),(R Z5610 u100 100),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2541,Z6978,Z2541,Z2541⟩,Z3540⟩,⟨⟨(R u15 Z519 15),(R (R Z4981 u76 76) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1831,(R (R Z5788 u100 100) u126 126),Z1831,Z1831⟩,⟨(R u63 Z2811 63),(R (R Z7338 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3774⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z5100 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2109,Z6054,Z2109,Z2109⟩,⟨(R u63 Z3023 63),(R (R Z7681 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z158,(R (R Z4741 u76 76) u100 100),Z158,Z158⟩,⟨(R u32 Z1187 32),(R Z5431 u93 93),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6785,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,Z3318⟩,⟨⟨Z372,(R (R Z4874 u38 38) u102 102),Z372,Z372⟩,⟨(R (R Z1468 u30 30) u31 31),Z5629,(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u49 Z2610 49),(R (R Z7102 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3595⟩,⟨⟨(R Z591 u44 44),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1977,(R (R Z5804 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2863,(R (R (R Z7496 u44 44) u88 88) u108 108),Z2863,Z2863⟩,Z3858⟩,⟨⟨Z917,(R (R Z5154 u78 78) u100 100),Z917,Z917⟩,⟨Z2143,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2143,Z2143⟩,⟨Z3068,(R (R Z7798 u44 44) u108 108),Z3068,Z3068⟩,(R (R Z4219 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4368 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R Z5210 u93 93),Z971,Z971⟩,⟨Z2187,(R (R Z6474 u44 44) u108 108),Z2187,Z2187⟩,Z3182⟩,⟨⟨(R u1 Z213 1),Z4780,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R (R Z5474 u38 38) u102 102),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2495,(R (R Z6851 u44 44) u108 108),Z2495,Z2495⟩,Z3432⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5700 u93 93),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R Z2698 u100 100) 116),(R (R Z7214 u82 82) u88 88),(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,Z3665⟩,⟨⟨(R u15 Z730 15),(R Z5033 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z5830,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z7556 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4574 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z5254 u93 93),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2300,(R (R Z6686 u44 44) u108 108),Z2300,Z2300⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4830,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u113 Z2528 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨Z460,(R Z4935 u76 76),Z460,Z460⟩,⟨Z1782,(R Z5766 u100 100),Z1782,Z1782⟩,⟨Z2750,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2750,Z2750⟩,Z3735⟩,⟨⟨(R u79 Z751 79),(R (R Z5056 u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5899 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R Z2987 u26 26),Z7651,(R Z2987 u26 26),(R Z2987 u26 26)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4658,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,(R (R Z5283 u38 38) u102 102),Z1132,Z1132⟩,⟨Z2347,(R Z6754 u82 82),Z2347,Z2347⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z340 79),(R Z4861 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,(R Z5615 u100 100),Z1404,Z1404⟩,⟨(R u49 Z2549 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3550⟩,⟨⟨(R u79 Z550 79),(R Z4987 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1892 u38 38),(R (R Z5792 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2826 63),(R (R Z7378 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3817⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z5120 u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2115,(R (R Z6083 u44 44) u108 108),Z2115,Z2115⟩,⟨(R u63 Z3035 63),(R (R Z7749 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z162,(R Z4746 u76 76),Z162,Z162⟩,⟨(R u32 Z1199 32),Z5439,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R Z6793 u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,Z3327⟩,⟨⟨Z379,Z4879,Z379,Z379⟩,⟨(R Z1473 u31 31),Z5639,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z7147 u44 44) u108 108),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),(R (R Z5016 u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1990,(R (R Z5808 u38 38) u102 102),Z1990,Z1990⟩,⟨(R Z2882 u52 52),(R Z7505 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3864⟩,⟨⟨Z939,(R (R (R Z5158 u38 38) u78 78) u102 102),Z939,Z939⟩,⟨Z2153,Z6302,Z2153,Z2153⟩,⟨(R (R Z3095 u44 44) u52 52),(R (R Z7818 u44 44) u108 108),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩,(R Z4250 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27288 ok27288)
