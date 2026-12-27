import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s34860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067577) (lf 6051198663690790535176) (lf 57349)) (node (lf 1237135) (lf 1116999922454822970) (lf 7305739413381651562546) (lf 1237135)) (node (lf 68723570745373) (lf 819747494782402600) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 846753702135431180) (lf 778319) (lf 778319))) (node (node (lf 9740061028098951421958) (lf 3195187) (lf 7231790286609372577804) (lf 9740061028098951421958)) (node (lf 2751766537) (lf 1116976278524854288) (lf 8707773033276978577468) (lf 2751766537)) (node (lf 1053955576127045770) (lf 1080980466318344236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781927) (lf 1004403882979688484) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3408225) (lf 9002920912068589207564) (lf 10134659219)) (node (lf 4362461229) (lf 1135024762163740688) (lf 4362461229) (lf 4362461229)) (node (lf 133604958691475) (lf 9150566947541339553850) (lf 133604958691475) (lf 133604958691475)) (node (lf 1990771) (lf 1004411580500721714) (lf 1990771) (lf 1990771))) (node (node (lf 828750302635278472) (lf 927848735823216664) (lf 9003074038853966594068) (lf 828750302635278472)) (node (lf 93696104730989123407855638) (lf 9298086838244058185752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967193) (lf 9298276023513268551766) (lf 8120967193) (lf 8120967193)) (node (lf 8389615707) (lf 909835989198389318) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1204363) (lf 3162371) (lf 6936723444023752441864) (lf 1204363)) (node (lf 10805813401) (lf 954876381639639118) (lf 891810588123512882) (lf 10805813401)) (node (lf 1564855) (lf 963862685005905960) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181))) (node (node (lf 80396297311661228071944203) (lf 3178813) (lf 8707601870102859120652) (lf 80396297311661228071944203)) (node (lf 32438613270539) (lf 1080956277062172688) (lf 8117477227315245695044) (lf 32438613270539)) (node (lf 7315628113) (lf 837765192497971246) (lf 7315628113) (lf 7315628113)) (node (lf 1117024664420122792) (lf 1004423674189283364) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10182981046450943836164) (lf 3277173) (lf 9002749779680795328532) (lf 10182981046450943836164)) (node (lf 7583834153) (lf 756688303235072024) (lf 7583834153) (lf 7583834153)) (node (lf 6241820741) (lf 1080981565829988416) (lf 6241820741) (lf 6241820741)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 1286173) (lf 954870333855924252) (lf 7748434241857140441124) (lf 1286173)) (node (lf 35737953558553) (lf 9298275989428408090648) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733373595) (lf 120959097626716) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 945866985240674378) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 828737103596027912) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 1080980471888609364) (lf 882806687403638840) (lf 10773348921001831055364)) (node (lf 1026937276495052932) (lf 8265123222106065813544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990891) (lf 860290892853379092) (lf 1990891) (lf 1990891))) (node (node (lf 3020136461) (lf 3211591) (lf 8707664920497642422284) (lf 3020136461)) (node (lf 3020251173) (lf 954858784151683088) (lf 945866977925791818) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 9150666020136072118318) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 891817740720455718) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295408773) (lf 3359103) (lf 7748461254658811691028) (lf 14295408773)) (node (lf 133603213598867) (lf 1134990677302935576) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 8855401038958056620110) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114389) (lf 1004410481660166204) (lf 16712114389) (lf 16712114389))) (node (node (lf 121506572230797) (lf 4496818220) (lf 7453376408669798318116) (lf 121506572230797)) (node (lf 136901614297241) (lf 9150404801462079504412) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869853) (lf 860290892048072712) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527037) (lf 122610311200848) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3490079) (lf 8707754990291166740488) (lf 4765048839)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 8707809059874974351416) (lf 127005338443943)) (node (lf 1630405) (lf 102258876825644) (lf 1630405) (lf 1630405)) (node (lf 1876133) (lf 1004418175557320724) (lf 1876133) (lf 1876133))) (node (node (lf 11745222795) (lf 3227987) (lf 9002857861673805905932) (lf 11745222795)) (node (lf 33538124849165) (lf 954876376337989648) (lf 33538124849165) (lf 33538124849165)) (node (lf 7584096337) (lf 9150539923744552026166) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 860288695306485802) (lf 7449731119) (lf 7449731119))) (node (node (lf 31337759285257) (lf 116559171977232) (lf 8707745989688981749780) (lf 31337759285257)) (node (lf 16443187365) (lf 8264979098121896673304) (lf 16443187365) (lf 16443187365)) (node (lf 118211661586583) (lf 9150548947436481200212) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 107764957970500) (lf 16577781975) (lf 16577781975))) (node (node (lf 8117414157133615890572) (lf 1008901984982138926) (lf 8707745999584586399782) (lf 8117414157133615890572)) (node (lf 138001260109995) (lf 9150512887853136592924) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733455517) (lf 1004423672310235144) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 1098999263142862940) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 90119) (lf 8658034801) (lf 666607517010395144) (lf 90119)) (node (lf 1826959) (lf 116553870237760) (lf 7231970451485188653106) (lf 1826959)) (node (lf 11658900736126696652828) (lf 1080956277062205480) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1827023) (lf 909832137485139980) (lf 1827023) (lf 1827023))) (node (node (lf 11342520455) (lf 3326259) (lf 8117234002149041668108) (lf 11342520455)) (node (lf 92919941079177) (lf 927827290380009488) (lf 1098981670956695612) (lf 92919941079177)) (node (lf 6241787979) (lf 1117010363385823276) (lf 6241787979) (lf 6241787979)) (node (lf 2040039) (lf 1004410480049553444) (lf 2040039) (lf 2040039))) (node (node (lf 12013723795) (lf 3514795) (lf 1098955282677628940) (lf 12013723795)) (node (lf 3154452497) (lf 1117015860944044048) (lf 3154452497) (lf 3154452497)) (node (lf 8043744303020015894674) (lf 954876376337989696) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332403) (lf 122607492530226) (lf 8255332403) (lf 8255332403))) (node (node (lf 6107144219) (lf 981891931351760920) (lf 6789167521225479897124) (lf 6107144219)) (node (lf 135802102669491) (lf 9150539907251877609496) (lf 135802102669491) (lf 135802102669491)) (node (lf 1549304248956256280) (lf 9150666047623862812768) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980599019) (lf 122608834707526) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3285391) (lf 6936741458422261956616) (lf 1597587)) (node (lf 303139) (lf 981897979403911246) (lf 9002920932959310135346) (lf 303139)) (node (lf 1597507) (lf 1134999473396121640) (lf 1597507) (lf 1597507)) (node (lf 942187) (lf 1098955282677751820) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3375425) (lf 6789167508031340363788) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 100059182366736) (lf 990899676335702084) (lf 90068884532267570048622626)) (node (lf 6241689613) (lf 1008901980485582894) (lf 6241689613) (lf 6241689613)) (node (lf 7181262891) (lf 1098983323445657636) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235091) (lf 3375481) (lf 8707628896098669903892) (lf 117108257235091)) (node (lf 32439284424723) (lf 8264898033328603856920) (lf 32439284424723) (lf 32439284424723)) (node (lf 5704818709) (lf 1117015860944044096) (lf 5704818709) (lf 5704818709)) (node (lf 13724936103172250681428) (lf 122607895183416) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 8707691955289546227748) (lf 51129237020685)) (node (lf 66524279136281) (lf 9297915703657241051164) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 860268901815189512) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 990902975072010314) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 846751502105542664) (lf 13221568645)) (node (lf 1026913085091496068) (lf 1008923975214694486) (lf 9002893914660080746552) (lf 1026913085091496068)) (node (lf 12027736550504854511682) (lf 819750793317302316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990819) (lf 882786897200971796) (lf 1990819) (lf 1990819))) (node (node (lf 9463480452) (lf 3162443) (lf 7305739392490930634764) (lf 9463480452)) (node (lf 33538124898341) (lf 1116988373152940048) (lf 9002956974950468698186) (lf 33538124898341)) (node (lf 131405532684431) (lf 927841584031465526) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091627) (lf 105014501179430) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838675991) (lf 3473791) (lf 7231970434992514236436) (lf 5838675991)) (node (lf 12416606357) (lf 8264925054926368129048) (lf 12416606357) (lf 12416606357)) (node (lf 1098999269653364932) (lf 8855419053356566134862) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547861) (lf 1004418178241675324) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914654638221) (lf 123156241842220) (lf 8707773020082839044132) (lf 103914654638221)) (node (lf 136901614182553) (lf 8855274910680699322396) (lf 136901614182553) (lf 136901614182553)) (node (lf 53332555767837) (lf 1004410478170505224) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 134155384815696) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355786375) (lf 3227941) (lf 1062924286098538504) (lf 13355786375)) (node (lf 8486322024707362447522) (lf 1135039060579942512) (lf 7453367414664683094076) (lf 8486322024707362447522)) (node (lf 13289160840) (lf 1135009369000722476) (lf 13289160840) (lf 13289160840)) (node (lf 16443547845) (lf 1062954525352886292) (lf 16443547845) (lf 16443547845))) (node (node (lf 13892968591) (lf 3178841) (lf 7748515293456293724172) (lf 13892968591)) (node (lf 1433647) (lf 1080977167783411728) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 8855446061760190873654) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 891806191083634730) (lf 16175194287) (lf 16175194287))) (node (node (lf 84626873552489231146975240) (lf 123158389325840) (lf 909808493958610964) (lf 84626873552489231146975240)) (node (lf 16443220117) (lf 963853888912883736) (lf 16443220117) (lf 16443220117)) (node (lf 1108007568553951382) (lf 9150593983432754987092) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 945863686705791044) (lf 2039929) (lf 2039929))) (node (node (lf 778267) (lf 107214598045750) (lf 1062940778772955174) (lf 778267)) (node (lf 9224227824150619963546) (lf 9298113862040845713436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218653) (lf 1098953083654496264) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 1099008066416705644) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1106053) (lf 8657969217) (lf 9002677715489687502856) (lf 1106053)) (node (lf 4362346525) (lf 123156241842240) (lf 8707709977384637136946) (lf 4362346525)) (node (lf 16980091037) (lf 783718698434543656) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474209) (lf 76972189941772) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 11342651529) (lf 3178809) (lf 6567779557548658819084) (lf 11342651529)) (node (lf 11342766217) (lf 1116978477548142608) (lf 9003074060844199149628) (lf 11342766217)) (node (lf 7315480645) (lf 1080987063388209196) (lf 7315480645) (lf 7315480645)) (node (lf 16175112361) (lf 909832139095752740) (lf 16175112361) (lf 16175112361))) (node (node (lf 14161436819) (lf 3342691) (lf 9003074034455920082956) (lf 14161436819)) (node (lf 7583686673) (lf 6715317487938654404632) (lf 7583686673) (lf 7583686673)) (node (lf 1744981) (lf 1080977167783411776) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1062954527366152242) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550643867) (lf 1080953530968047640) (lf 765702101975515172) (lf 12550643867)) (node (lf 135801968418983) (lf 9150548914451132366872) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398212635) (lf 122606552866852) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 990900776048754758) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 6936777487219280986120) (lf 1409359877)) (node (lf 1351843) (lf 1080977173353726030) (lf 9002956961756329164850) (lf 1351843)) (node (lf 680003) (lf 8265069178910537269288) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 860278798225293332) (lf 1925349) (lf 1925349))) (node (node (lf 13624369291) (lf 3522881) (lf 7748398199865981878284) (lf 13624369291)) (node (lf 129205167055019) (lf 116553870049296) (lf 8707809066472044118084) (lf 129205167055019)) (node (lf 12249052440094292082700) (lf 8043708253324154880046) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906726059) (lf 860285396503117862) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321931657349) (lf 3539321) (lf 7748434233061047418900) (lf 86321931657349)) (node (lf 11289920815357025861650) (lf 837753097467297816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045589) (lf 1135043453861691456) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 1004423675531460664) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 85837127663781805736280084) (lf 92369916002344) (lf 8117414159328276348964) (lf 85837127663781805736280084)) (node (lf 66524279021593) (lf 981870486713892892) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 1004392885984198664) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1062972121162809418) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 9002857859474782650376) (lf 11074183301)) (node (lf 56628540153895) (lf 1117010368419266646) (lf 909828285167910968) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 1008901980485435436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693637) (lf 909832138022010900) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3457357) (lf 8117396131735627300876) (lf 1171471)) (node (lf 59927477723179) (lf 113254932676624) (lf 1098993765584617552) (lf 59927477723179)) (node (lf 1071978770998018190) (lf 1080963973643763766) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 131957302051044) (lf 990896932522786854) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282175639) (lf 13086588944) (lf 8117414150532183326740) (lf 12282175639)) (node (lf 16443220147) (lf 7600878297068635340824) (lf 16443220147) (lf 16443220147)) (node (lf 9003002017000365523092) (lf 9150593980134220103758) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 1062952873400983612) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572181645) (lf 136350381572140) (lf 8707809048879858073636) (lf 121506572181645)) (node (lf 67624059232307) (lf 1008892084880932892) (lf 67624059232307) (lf 67624059232307)) (node (lf 8389369941) (lf 1004413776705437704) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 1062964968028889170) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 8707854069482969071624) (lf 13355901063)) (node (lf 1384489) (lf 83565836697616) (lf 8707746011679214305340) (lf 1384489)) (node (lf 6107521035) (lf 123151745286188) (lf 6107521035) (lf 6107521035)) (node (lf 6912794663) (lf 1098959680724262932) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435957257) (lf 3359067) (lf 7453376395475658784780) (lf 5435957257)) (node (lf 96218744414351) (lf 1008922871206674448) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1008908577555349562) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 945860936517435434) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954912905) (lf 138551552344080) (lf 9002920916466635718676) (lf 88520954912905)) (node (lf 1098981675520901268) (lf 1116976278525181976) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8120885333) (lf 8855419057754612645974) (lf 8120885333) (lf 8120885333)) (node (lf 13872528070710259515448) (lf 990899676537126980) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1319063) (lf 1080963977066709046) (lf 7453331375972059414570) (lf 1319063)) (node (lf 35738222026781) (lf 9150548916650155622428) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 1004384090159480844) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056383) (lf 6789032397843495747592) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1597573) (lf 17249050849) (lf 6936714436824497684488) (lf 1597573)) (node (lf 6509830169) (lf 136350381572160) (lf 7748515314347014651954) (lf 6509830169)) (node (lf 516155) (lf 9150404808059149271080) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 1004418175020449804) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5033271307) (lf 3326265) (lf 7305649320498383061004) (lf 5033271307)) (node (lf 12416524425) (lf 92363272028176) (lf 8707755023276515573828) (lf 12416524425)) (node (lf 7315480589) (lf 1135039055815114796) (lf 7315480589) (lf 7315480589)) (node (lf 2040049) (lf 122606553006116) (lf 2040049) (lf 2040049))) (node (node (lf 10182728842672787832836) (lf 3457393) (lf 6936714443421567451156) (lf 10182728842672787832836)) (node (lf 4362444817) (lf 7895909108658213191704) (lf 4362444817) (lf 4362444817)) (node (lf 5704933397) (lf 1117009263874179136) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 1004406083345154104) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 1135014318682636312) (lf 7231925407792333471780) (lf 12550627467)) (node (lf 9076653869361651826838) (lf 8855446045267516456984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439179) (lf 105015709261880) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 1099000917913403462) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 8707664918298619166728) (lf 2483134469)) (node (lf 1351717) (lf 963886881576763476) (lf 7453331383668640809016) (lf 1351717)) (node (lf 1728707) (lf 9150539916047970631720) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1004400583371014164) (lf 1925351) (lf 1925351))) (node (node (lf 15944059559947) (lf 3260741) (lf 7231925394598193938444) (lf 15944059559947)) (node (lf 1053944579064422562) (lf 131948911886352) (lf 9003074065242245660740) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 9150548926545760272430) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 860290894061338662) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3391869) (lf 7231952420594004721684) (lf 117108257235077)) (node (lf 12550824083) (lf 963853888912719896) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 8855392031758801862734) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662549) (lf 1098983324787834936) (lf 16443662549) (lf 16443662549))) (node (node (lf 86322065875085) (lf 1080956280485314600) (lf 882795692287361060) (lf 86322065875085)) (node (lf 12416639145) (lf 6862972507520915324956) (lf 12416639145) (lf 12416639145)) (node (lf 53332555816989) (lf 860285394489851912) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 115455096930384) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1105927) (lf 3522845) (lf 8117450172732132589576) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1080983768276009050) (lf 990893079265935416) (lf 88859811084653856798556166)) (node (lf 15503909063) (lf 100059853537324) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 81370236452884) (lf 6778560549) (lf 6778560549))) (node (node (lf 5301723147) (lf 3490127) (lf 7453331359479384997900) (lf 5301723147)) (node (lf 7315234853) (lf 123151745286160) (lf 9003002015344788996178) (lf 7315234853)) (node (lf 5436465169) (lf 8043708257722201391158) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 1062972118746890278) (lf 1957999) (lf 1957999))) (node (node (lf 12282159239) (lf 10939269136) (lf 7453367392674450538516) (lf 12282159239)) (node (lf 12685090981) (lf 8855256894083166552088) (lf 12685090981) (lf 12685090981)) (node (lf 5839151127) (lf 9298276019115222040654) (lf 5839151127) (lf 5839151127)) (node (lf 16712130775) (lf 1004411581708681284) (lf 16712130775) (lf 16712130775))) (node (node (lf 8117288054694580748428) (lf 107214061174830) (lf 828753596270444582) (lf 8117288054694580748428)) (node (lf 94905178124558541550600218) (lf 7896134290838605381660) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 945860934235734024) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 1099000918718709842) (lf 1056863) (lf 1056863)))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 6272559594774731063308) (lf 79790579942186610048679940)) (node (lf 3825541159) (lf 927825091356721168) (lf 7748524327043827548220) (lf 3825541159)) (node (lf 120410416439435) (lf 1008919572671741996) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892519) (lf 860280998322323492) (lf 1892519) (lf 1892519))) (node (node (lf 5570207763) (lf 3490139) (lf 909804095912099852) (lf 5570207763)) (node (lf 1071961176664260750) (lf 981902372551442448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605092925651) (lf 8265069188806141919290) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323242064) (lf 860288695843356722) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 6789122479188201341064) (lf 878304192119652376) (lf 8707809040083765051412) (lf 6789122479188201341064)) (node (lf 1499191) (lf 8043708241229526974488) (lf 1499191) (lf 1499191)) (node (lf 8120885273) (lf 9150593984532266614870) (lf 8120885273) (lf 8120885273)) (node (lf 16712114361) (lf 1062972120760156228) (lf 16712114361) (lf 16712114361))) (node (node (lf 1269911) (lf 954870335869190202) (lf 8707746001783609655338) (lf 1269911)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 860285394758287372) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 630578719991365640) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 90117) (lf 8658067569) (lf 6789068426640514777096) (lf 90117)) (node (lf 1564823) (lf 1135014320964337722) (lf 828760193340211250) (lf 1564823)) (node (lf 11658630518499585654812) (lf 837761893560320040) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1843423) (lf 882810539720867852) (lf 1843423) (lf 1843423))) (node (node (lf 9740061028098951421956) (lf 3227955) (lf 7453151215494289850380) (lf 9740061028098951421956)) (node (lf 31338833158153) (lf 85764859985936) (lf 945859281344397372) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 1117009263874179116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15503777959) (lf 860290893927120932) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 3440993) (lf 945832893065330700) (lf 10403094675)) (node (lf 3154485265) (lf 1008926169741606928) (lf 3154485265) (lf 3154485265)) (node (lf 133605361377491) (lf 9150593969139103825978) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 909832140035276850) (lf 7852679251) (lf 7852679251))) (node (node (lf 828750302635262088) (lf 954870333587488792) (lf 6789149506826970382372) (lf 828750302635262088)) (node (lf 93696104730989123407757334) (lf 7896161310237346398232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956272724) (lf 8855446081551400173658) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389615675) (lf 909835982755938374) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7453232278088559411208) (lf 1335435)) (node (lf 15100813469) (lf 954876383787122766) (lf 9002902918560800620594) (lf 15100813469)) (node (lf 1564847) (lf 1008898681950699560) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1062926485121916940) (lf 827459) (lf 827459))) (node (node (lf 9597722763) (lf 3277117) (lf 9002749775282748817420) (lf 9597722763)) (node (lf 58827831877675) (lf 1116985074618007568) (lf 8707773037675025088580) (lf 58827831877675)) (node (lf 6241787917) (lf 7822257252446690033710) (lf 6241787917) (lf 6241787917)) (node (lf 1925227) (lf 1062954526426628132) (lf 1925227) (lf 1925227))) (node (node (lf 10182981046451145187332) (lf 3309941) (lf 8707610881700160389140) (lf 10182981046451145187332)) (node (lf 7583637521) (lf 6715371531134182948888) (lf 7583637521) (lf 7583637521)) (node (lf 7852499029) (lf 1117010363385823296) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 909832140437930040) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537051025421) (lf 963877533110681628) (lf 9002812838871671652388) (lf 33537051025421)) (node (lf 66524816023607) (lf 756690502258327580) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407855819) (lf 129755190755423) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 945866978798223434) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 8707691939896383438856) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 1117009268907638868) (lf 7748515317645549535288) (lf 10773348923200854310916)) (node (lf 1630279) (lf 8855446054063609479208) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 846758100181942292) (lf 1925315) (lf 1925315))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 9002812825677532119052) (lf 80999653353768227677749252)) (node (lf 4094009387) (lf 963865983540641808) (lf 990902974870585418) (lf 4094009387)) (node (lf 131405532717255) (lf 837769590544482358) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 1004411579695415334) (lf 7584194605) (lf 7584194605))) (node (node (lf 7822122132367603810436) (lf 3383707) (lf 8117396136133673811988) (lf 7822122132367603810436)) (node (lf 8929061901273685835922) (lf 6715398552731947221016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 9150548944137946316878) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 891816086688284732) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730843) (lf 13086752812) (lf 7748524313849688014884) (lf 121508719730843)) (node (lf 12416524441) (lf 837755296893321244) (lf 12416524441) (lf 12416524441)) (node (lf 68725718605853) (lf 1004406080123928584) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 129749620613200) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 909801896888844296) (lf 9597689991)) (node (lf 127005875314855) (lf 1117015865977405536) (lf 9002956965054864048184) (lf 127005875314855)) (node (lf 13356277897) (lf 954865381221548076) (lf 13356277897) (lf 13356277897)) (node (lf 16443613413) (lf 990896931314827284) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892706443) (lf 3277139) (lf 7305793435686459179020) (lf 13892706443)) (node (lf 59927477723173) (lf 963883575726948368) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223377) (lf 9298113876334496874550) (lf 6510223377) (lf 6510223377)) (node (lf 16175194347) (lf 860290894329774122) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893641) (lf 116561319460880) (lf 9002893894868871446548) (lf 1677893641)) (node (lf 16443187349) (lf 9150422813661565763608) (lf 16443187349) (lf 16443187349)) (node (lf 135804116164759) (lf 9298122900026426048596) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 107758515519556) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 1008913530592428078) (lf 891803991053746214) (lf 270363)) (node (lf 7010609527555859234970) (lf 7896161312436369653788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766813) (lf 1062924286098661384) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 1099000919389798492) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 155655) (lf 8658034785) (lf 7748299118475156291592) (lf 155655)) (node (lf 8191210140627507527822) (lf 116561319460928) (lf 846774591849726002) (lf 8191210140627507527822)) (node (lf 12685107357) (lf 1116985074618040360) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 909804096918732812) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325701) (lf 3359031) (lf 8707529812508821061644) (lf 92919001325701)) (node (lf 11342766245) (lf 954848888546885648) (lf 8117513251714218213436) (lf 11342766245)) (node (lf 7315529803) (lf 1008926169741606956) (lf 7315529803) (lf 7315529803)) (node (lf 16711999657) (lf 891817740586237988) (lf 16711999657) (lf 16711999657))) (node (node (lf 14161207443) (lf 3539297) (lf 8707809035685718540300) (lf 14161207443)) (node (lf 7583686697) (lf 1135030259721961488) (lf 7583686697) (lf 7583686697)) (node (lf 8929188018558074372242) (lf 963883575726948416) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 1004418177570586674) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107389979) (lf 1008889885857439768) (lf 6936741473815424745508) (lf 6107389979)) (node (lf 101717107859607) (lf 8043744270026546003992) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 945864779774967878) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7158066364012550996100) (lf 3293443) (lf 7231889363602151653384) (lf 7158066364012550996100)) (node (lf 319523) (lf 1008919577168183374) (lf 945853783786258482) (lf 319523)) (node (lf 565315) (lf 7822347321140702724136) (lf 565315) (lf 565315)) (node (lf 942115) (lf 1099000914021089292) (lf 942115) (lf 942115))) (node (node (lf 11476787339) (lf 3408193) (lf 6936741460621285212172) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 102258474057744) (lf 1062957271447371844) (lf 90068884478223274941366282)) (node (lf 7315431437) (lf 1080959575597252654) (lf 7315431437) (lf 7315431437)) (node (lf 16040960235) (lf 1098968476817285156) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537312403) (lf 3408249) (lf 6789203541226405904404) (lf 10537312403)) (node (lf 63225878470707) (lf 9150341748868272947224) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852433429) (lf 1135030259721961536) (lf 7852433429) (lf 7852433429)) (node (lf 13724918087124272316500) (lf 945860937456959544) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 7231970443788607258660) (lf 51131384569877)) (node (lf 35737953443865) (lf 783712100156801052) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1004423676739420234) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 10000375941) (lf 3326229) (lf 7748479262460251439112) (lf 10000375941)) (node (lf 1368103) (lf 1008923977362178134) (lf 891813886658396216) (lf 1368103)) (node (lf 12027664488512300269574) (lf 837765192095219756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8929278100447367282850) (lf 1004410478975811604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10470137994) (lf 3244363) (lf 7453313345080875483148) (lf 10470137994)) (node (lf 24741897609229) (lf 100059853537296) (lf 8707854105766852788298) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 954863182198341686) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104396091621) (lf 91265841102886) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838921751) (lf 3506559) (lf 7453331363877431509012) (lf 5838921751)) (node (lf 16443187379) (lf 8855220865286147522584) (lf 16443187379) (lf 16443187379)) (node (lf 990909030104334484) (lf 9150566958536455831630) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9298276040563618513108) (lf 990895278490615868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 121506840682637) (lf 123158389325868) (lf 990882084149657636) (lf 121506840682637)) (node (lf 1116994424628641944) (lf 9150422815860589019164) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389402717) (lf 1004411577682149384) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 990907379560972370) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11208351879) (lf 3260709) (lf 1098953083654373384) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1135043458626453624) (lf 882808886426894396) (lf 8486285992611741450374)) (node (lf 1663051) (lf 113254932676652) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1062930883168428052) (lf 16443547813) (lf 16443547813))) (node (node (lf 1140957193) (lf 3211609) (lf 8117450174931155845132) (lf 1140957193)) (node (lf 3154468903) (lf 1117005965339246608) (lf 3154468903) (lf 3154468903)) (node (lf 50033618231379) (lf 9150593966940080570422) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 909832139498405930) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122774184073) (lf 131952334995472) (lf 7748542319452104507412) (lf 84122774184073)) (node (lf 16443023509) (lf 981868287690801176) (lf 16443023509) (lf 16443023509)) (node (lf 1108007568553853078) (lf 9298167936022699835476) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8658034805) (lf 945863680263340100) (lf 8658034805) (lf 8658034805))) (node (node (lf 778263) (lf 954870335600754742) (lf 1098969576328790054) (lf 778263)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053717661) (lf 1099000913752653832) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 5460866824533992112136) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138821) (lf 8657838145) (lf 6125057697579801018376) (lf 1138821)) (node (lf 6509830173) (lf 123158389325888) (lf 9002857882564526833714) (lf 6509830173)) (node (lf 138551150198940) (lf 7822203205952626606120) (lf 138551150198940) (lf 138551150198940)) (node (lf 140752589668572) (lf 122604942393356) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 756688309476966532) (lf 3211577) (lf 6789140486433576091660) (lf 756688309476966532)) (node (lf 101716168319113) (lf 1134992876326060048) (lf 7453376426261984362564) (lf 101716168319113)) (node (lf 5033730061) (lf 1117015860944044076) (lf 5033730061) (lf 5033730061)) (node (lf 2040037) (lf 1004413778584485924) (lf 2040037) (lf 2040037))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 6272631656766815633428) (lf 7748434236364146507923)) (node (lf 4362444841) (lf 6862891440528599253016) (lf 4362444841) (lf 4362444841)) (node (lf 6241820755) (lf 1117005965339246656) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 1098983324385181746) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698127515) (lf 1080971123154092056) (lf 8117333094534983532580) (lf 14698127515)) (node (lf 7010591510958326464662) (lf 9298122867041077215256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104575551798932480008470554) (lf 105014367084580) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 1004423676470984774) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 7231925392399170682888) (lf 2483101701)) (node (lf 1368227) (lf 1117005968225271886) (lf 9003001997752602951730) (lf 1368227)) (node (lf 1614019) (lf 8855364989270316662824) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1004393986301149204) (lf 1990885) (lf 1990885))) (node (node (lf 13624500363) (lf 3547567) (lf 8707628891700623392780) (lf 13624500363)) (node (lf 129204361715851) (lf 117653515894800) (lf 9002956971651933814852) (lf 129204361715851)) (node (lf 12249124504285802479628) (lf 8855392014166615818286) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16040943819) (lf 1004400584578973734) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537345173) (lf 3187075) (lf 8707664924895688933396) (lf 10537345173)) (node (lf 12550856883) (lf 83567179038744) (lf 12550856883) (lf 12550856883)) (node (lf 64327135043605) (lf 7896161339924160348238) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114419) (lf 1062954527768805432) (lf 16712114419) (lf 16712114419))) (node (node (lf 85837127663781805736280076) (lf 954870334661230632) (lf 8707709969688055742500) (lf 85837127663781805736280076)) (node (lf 11511308769138242404392) (lf 1008892084880769052) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 53332555817045) (lf 860278797419986952) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 1098989372571549770) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 7453367386077380771848) (lf 13221666949)) (node (lf 30239724199943) (lf 1135024766928781398) (lf 8117477220718175928376) (lf 30239724199943)) (node (lf 14430101703) (lf 1080959575597105196) (lf 14430101703) (lf 14430101703)) (node (lf 7315693605) (lf 909808494965243924) (lf 7315693605) (lf 7315693605))) (node (node (lf 3154255887) (lf 3359055) (lf 8707691942095406694412) (lf 3154255887)) (node (lf 59926403964941) (lf 116553870213136) (lf 1062970465587003472) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 1116992771199598646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573168874) (lf 1004423674323501094) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 14429659287) (lf 95668450738192) (lf 8707709960891962720276) (lf 14429659287)) (node (lf 12013838485) (lf 7822239225953552613400) (lf 12013838485) (lf 12013838485)) (node (lf 1098999269653250196) (lf 9298167932724164952142) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 7986667575) (lf 1098983325056270396) (lf 7986667575) (lf 7986667575))) (node (node (lf 121508719730837) (lf 136352529055788) (lf 8707854084876131860516) (lf 121508719730837)) (node (lf 32439015923739) (lf 1080949679992602652) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 105012487913480) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 1062972121699680338) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 9003001974662858768392) (lf 13356032135)) (node (lf 2751782949) (lf 783709901133381648) (lf 9002893916859104002108) (lf 2751782949)) (node (lf 50033081278475) (lf 131948912050220) (lf 50033081278475) (lf 50033081278475)) (node (lf 1958119) (lf 1099000914557960212) (lf 1958119) (lf 1958119))) (node (node (lf 82209907356971112272592904) (lf 3391835) (lf 891789697402585100) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 1080980466318344208) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 1080966172667019322) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 1004423674591936554) (lf 16040714415) (lf 16040714415))) (node (node (lf 101715631349909) (lf 878287699444989976) (lf 1062930883168305172) (lf 101715631349909)) (node (lf 1098979476094877844) (lf 1134990677303099416) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 5839167513) (lf 9150566962934502342742) (lf 5839167513) (lf 5839167513)) (node (lf 16712130805) (lf 1004423676336767044) (lf 16712130805) (lf 16712130805))) (node (node (lf 1319055) (lf 1080971125167358006) (lf 846770193803214890) (lf 1319055)) (node (lf 68723839311931) (lf 8265123215508996046876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 860277698176778252) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023663) (lf 6936606350433440595976) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 738665111048454152) (lf 1138823)) (node (lf 4362346513) (lf 136352529055808) (lf 8707746006181656166450) (lf 4362346513)) (node (lf 516151) (lf 837761893963087912) (lf 516151) (lf 516151)) (node (lf 140752589668512) (lf 990896930777956364) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 2885804043) (lf 3359035) (lf 7453223273088327909388) (lf 2885804043)) (node (lf 828755251310133384) (lf 927833887449874448) (lf 9002902928456405270596) (lf 828755251310133384)) (node (lf 6241787973) (lf 1135043453861691436) (lf 6241787973) (lf 6241787973)) (node (lf 16712081577) (lf 945860936114782244) (lf 16712081577) (lf 16712081577))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 7305649324896429572116) (lf 83418980732527781374738436)) (node (lf 7583834157) (lf 8264843990133075312664) (lf 7583834157) (lf 7583834157)) (node (lf 64327135158341) (lf 1135023662652096576) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315699) (lf 882810542673657912) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 878304192388087836) (lf 7305712384087305895972) (lf 14698111115)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 105015977697340) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727732084829) (lf 111063492853834) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 4630618117) (lf 3522827) (lf 9002812823478508863496) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 981901280086278228) (lf 8117414170323392626744) (lf 10773096719422698307588)) (node (lf 1613893) (lf 8043744278822639026216) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 860288693830090772) (lf 1990887) (lf 1990887))) (node (node (lf 24740957921293) (lf 3293509) (lf 7305712370893166362636) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 136347495268368) (lf 8707773038774536716358) (lf 1053937981793255562)) (node (lf 43435743043599) (lf 8265123225404600696878) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023324234301610) (lf 882810541465698342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295441557) (lf 3416479) (lf 7305739396888977145876) (lf 14295441557)) (node (lf 16308986035) (lf 1008889885857513496) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319301) (lf 9150539936938691559502) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028053) (lf 1099000916973879352) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386186389) (lf 1116999921246863400) (lf 7748515306650433257508) (lf 103914386186389)) (node (lf 12416639129) (lf 783712101364776988) (lf 12416639129) (lf 12416639129)) (node (lf 6241869909) (lf 1004400582565707784) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719069) (lf 122609640030288) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 8707745983091911983112) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1117012567442522202) (lf 1062950674377605176) (lf 88859811120682653817520134)) (node (lf 14430036103) (lf 954863182198259756) (lf 14430036103) (lf 14430036103)) (node (lf 1941733) (lf 122605479264276) (lf 1941733) (lf 1941733))) (node (node (lf 3154239495) (lf 3539279) (lf 846753701128798220) (lf 3154239495)) (node (lf 4094009357) (lf 131948912050192) (lf 9003074072938827055186) (lf 4094009357)) (node (lf 62128917192783) (lf 8265069186607118663734) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1098983323579875366) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429642887) (lf 13086752784) (lf 882786896194338836) (lf 14429642887)) (node (lf 12685090965) (lf 9150404799263056248856) (lf 12685090965) (lf 12685090965)) (node (lf 7986667591) (lf 8043744303011894837332) (lf 7986667591) (lf 7986667591)) (node (lf 16712130743) (lf 909834889686761540) (lf 16712130743) (lf 16712130743))) (node (node (lf 8117414157133615939732) (lf 954858784151855150) (lf 7231970444888118886438) (lf 8117414157133615939732)) (node (lf 103916399648939) (lf 8043708243428550230044) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 945830694914506760) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007727) (lf 1062970465587028060) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9739988966106397196292) (lf 3244331) (lf 6567707499954620760076) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 963853888912556048) (lf 9002902924058358759484) (lf 2751782921)) (node (lf 129207314768011) (lf 1080977167783411756) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911047) (lf 860285396368900132) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570224147) (lf 3539291) (lf 7748542315054057996300) (lf 5570224147)) (node (lf 1071961176664227982) (lf 1008923970718318608) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211795902611) (lf 9298113878533520130106) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194349) (lf 1004403883919212594) (lf 16175194349) (lf 16175194349))) (node (node (lf 720660063086346376) (lf 89620398735384) (lf 9002956945263654748180) (lf 720660063086346376)) (node (lf 31339772796967) (lf 8265069170114444247064) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 9298167937122211463254) (lf 8120967253) (lf 8120967253)) (node (lf 17249018041) (lf 1098986074036666436) (lf 17249018041) (lf 17249018041))) (node (node (lf 1269903) (lf 963877535123947578) (lf 1062942977796210730) (lf 1269903)) (node (lf 35738221912093) (lf 9298167905236374257692) (lf 35738221912093) (lf 35738221912093)) (node (lf 794719) (lf 860288693293219852) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 8117197971152999383048) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 155653) (lf 8658067553) (lf 6936642379230459625480) (lf 155653)) (node (lf 1826967) (lf 113260637044800) (lf 7748461271151486107698) (lf 1826967)) (node (lf 11658900736126696767532) (lf 92363272060968) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1827035) (lf 882782499154460684) (lf 1827035) (lf 1827035))) (node (node (lf 92919001325703) (lf 3277107) (lf 666609716033650700) (lf 92919001325703)) (node (lf 3825541129) (lf 837755296490422288) (lf 990895278289190972) (lf 3825541129)) (node (lf 8634058124478159274122) (lf 1008923970718318636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974503) (lf 1004406082002976804) (lf 1974503) (lf 1974503))) (node (node (lf 12013707411) (lf 3473761) (lf 990868890010124300) (lf 12013707411)) (node (lf 7583686701) (lf 1080983764853276688) (lf 7583686701) (lf 7583686701)) (node (lf 120410953375891) (lf 9298167921729048674362) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 1004413779524010034) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269787) (lf 963859940656201752) (lf 6936723459416915230756) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 8265096191712208519192) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145634328) (lf 9150593986731289870426) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8255135803) (lf 1004413780866187334) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1597579) (lf 3219847) (lf 747672310303211528) (lf 1597579)) (node (lf 15100813465) (lf 963883580894396494) (lf 909824986633027634) (lf 15100813465)) (node (lf 4362575929) (lf 1080956277062369320) (lf 4362575929) (lf 4362575929)) (node (lf 827427) (lf 1062972117002059788) (lf 827427) (lf 827427))) (node (node (lf 10403029131) (lf 3309885) (lf 6936723446222775697420) (lf 10403029131)) (node (lf 32438747488267) (lf 1134999473395925008) (lf 9002920942854914785348) (lf 32438747488267)) (node (lf 7315529741) (lf 954858784151830574) (lf 7315529741) (lf 7315529741)) (node (lf 7315742795) (lf 1062939679261450276) (lf 7315742795) (lf 7315742795))) (node (node (lf 86321931657363) (lf 3342709) (lf 6789167512429386874900) (lf 86321931657363)) (node (lf 7583834129) (lf 756688304577249304) (lf 7583834129) (lf 7583834129)) (node (lf 6241820693) (lf 1008926169741606976) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 1004413779926663224) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 33537319477269) (lf 981891931620196380) (lf 828752496758816804) (lf 33537319477269)) (node (lf 31339772715033) (lf 6862945485923151052828) (lf 31339772715033) (lf 31339772715033)) (node (lf 120410684874907) (lf 630578720997998600) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 1004418179181199434) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 7231970428395444469768) (lf 10000343173)) (node (lf 11342749829) (lf 1135023667417153620) (lf 8117450199120411656248) (lf 11342749829)) (node (lf 56630687948871) (lf 9150593959243499175976) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 1004406080929234964) (lf 1925283) (lf 1925283))) (node (node (lf 85771370446980) (lf 3293511) (lf 6936804511016068513804) (lf 85771370446980)) (node (lf 3020251149) (lf 1008901980485435408) (lf 1062960569982255178) (lf 3020251149)) (node (lf 113813078204559) (lf 7822257256844736544822) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389500973) (lf 909832139229970470) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 3408255) (lf 8707691946493453205524) (lf 1237015)) (node (lf 12685090995) (lf 783709902341521432) (lf 12685090995) (lf 12685090995)) (node (lf 134705007206549) (lf 9298122896727891165262) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 103360469008444) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521223348365) (lf 116561319460908) (lf 7748542328248197529636) (lf 88521223348365)) (node (lf 16711622825) (lf 7822257242551085383708) (lf 16711622825) (lf 16711622825)) (node (lf 6510321749) (lf 882810539452432392) (lf 6510321749) (lf 6510321749)) (node (lf 139104127525053) (lf 129757338239056) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134560903) (lf 3178789) (lf 8707773004689676255240) (lf 10134560903)) (node (lf 100617059360903) (lf 1135030264486920288) (lf 8707854095871248138296) (lf 100617059360903)) (node (lf 1630345) (lf 1008908577555300396) (lf 1630345) (lf 1630345)) (node (lf 15906676933) (lf 990873288258060308) (lf 15906676933) (lf 15906676933))) (node (node (lf 11745222791) (lf 3293523) (lf 7453367388276404027404) (lf 11745222791)) (node (lf 59926403915789) (lf 981897974504865808) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 8265105215404137693238) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 882810541734133802) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825410069) (lf 117660831105040) (lf 8707754996888236507156) (lf 3825410069)) (node (lf 12684927125) (lf 9297996766251510611992) (lf 12684927125) (lf 12684927125)) (node (lf 1108007568553951430) (lf 8265123246295321624660) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 122608700489796) (lf 16577650871) (lf 16577650871))) (node (node (lf 778273) (lf 1080971124630487086) (lf 909818389563260966) (lf 778273)) (node (lf 9224227824150620029098) (lf 8265096193911231774748) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218709) (lf 1062972116733624328) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105583) (lf 1099008064269221996) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 155659) (lf 8658034753) (lf 8117233999950018412552) (lf 155659)) (node (lf 2214830105) (lf 117660831105088) (lf 7748479285549995622450) (lf 2214830105)) (node (lf 16980091067) (lf 1134999473395957800) (lf 16980091067) (lf 16980091067)) (node (lf 6510321745) (lf 1004413776973873164) (lf 6510321745) (lf 6510321745))) (node (node (lf 10268778629) (lf 3424567) (lf 9002677717688710758412) (lf 10268778629)) (node (lf 101716168335497) (lf 963856087935844368) (lf 9002956967253887303740) (lf 101716168335497)) (node (lf 5436432397) (lf 1080983764853276716) (lf 5436432397) (lf 5436432397)) (node (lf 1892521) (lf 891802892548751396) (lf 1892521) (lf 1892521))) (node (node (lf 12013756563) (lf 3162467) (lf 9002956940865608237068) (lf 12013756563)) (node (lf 4362461201) (lf 1117024657037197328) (lf 4362461201) (lf 4362461201)) (node (lf 8929206032956583854226) (lf 981897974504865856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 990896933328093234) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537361555) (lf 1008889885857701912) (lf 7231889378995314442276) (lf 10537361555)) (node (lf 135802102669479) (lf 8265105198911463276568) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398278219) (lf 9298276029010826690656) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 1004418178912763974) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1089541) (lf 3326211) (lf 8707628889501600137224) (lf 1089541)) (node (lf 352291) (lf 1008919579315667022) (lf 990889780731052082) (lf 352291)) (node (lf 581699) (lf 7896134297435675148328) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 860277698713649172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3440961) (lf 7305676342096147333132) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 4295327760) (lf 1098986069003206724) (lf 90068884532266470469812234)) (node (lf 7315628045) (lf 1116988373153087534) (lf 7315628045) (lf 7315628045)) (node (lf 16846266603) (lf 1099000915631702052) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525670547) (lf 3449251) (lf 7231925398996240449556) (lf 117108525670547)) (node (lf 11289668611578869858322) (lf 783709901133545496) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327672045637) (lf 1117024657037197376) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781798484) (lf 1004418177973239864) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 51131384569869) (lf 1135014318951071772) (lf 7453331372673524531236) (lf 51131384569869)) (node (lf 66524816023593) (lf 837755296490553372) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 1062960575552520266) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 3424537) (lf 8117414143935113560072) (lf 11074117765)) (node (lf 30239724216359) (lf 1080981569252753494) (lf 8117459206319666413624) (lf 30239724216359)) (node (lf 12027736546106338197510) (lf 95661806960684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876069) (lf 891817739512496148) (lf 1876069) (lf 1876069))) (node (node (lf 85771370446980) (lf 3375437) (lf 828739302619283468) (lf 85771370446980)) (node (lf 59926403964965) (lf 1116992771199516688) (lf 9003074068540780544074) (lf 59926403964965)) (node (lf 999912930287337614) (lf 981884780365217846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135039063399416036) (lf 945860936248999974) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893331) (lf 107212584452112) (lf 846758099175309332) (lf 10268893331)) (node (lf 12685041829) (lf 9150368770466037219352) (lf 12685041829) (lf 12685041829)) (node (lf 1098999269653364884) (lf 9298140911126400680014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 1004423675799896124) (lf 2023543) (lf 2023543))) (node (node (lf 121508719763613) (lf 131952334995500) (lf 1062939679261327396) (lf 121508719763613)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 909832137216704520) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 990907373118521426) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355835527) (lf 3309861) (lf 8707809033486695284744) (lf 13355835527)) (node (lf 8486322021408760414342) (lf 702645106632753168) (lf 7748515319844572790844) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 116553870213164) (lf 6107553867) (lf 6107553867)) (node (lf 15369543845) (lf 1062972117538930708) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3277145) (lf 8707745985290935238668) (lf 44531361882121)) (node (lf 25841409253391) (lf 1135020364117164048) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222141603906) (lf 9150666024534118629430) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 105014769614890) (lf 16040943791) (lf 16040943791))) (node (node (lf 101715094462613) (lf 131954482479120) (lf 8117477200926966628372) (lf 101715094462613)) (node (lf 846777896962130068) (lf 1008889885857677336) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 9076798001593970114710) (lf 9298239993616737894484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122617) (lf 1004418178778546244) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 86441664369572614215221262) (lf 963877534855512118) (lf 9002812842170206535722) (lf 86441664369572614215221262)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520916) (lf 860268902083624972) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 6051162634893771505672) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 6272631650169745866760) (lf 1204357)) (node (lf 2214797329) (lf 131952334995520) (lf 7305793456577180106802) (lf 2214797329)) (node (lf 1564735) (lf 8855220874082240544808) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 945860934504169484) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1138699) (lf 3277113) (lf 6936714439023520940044) (lf 1138699)) (node (lf 12416524453) (lf 92361929850896) (lf 891820483728162884) (lf 12416524453)) (node (lf 7315628107) (lf 1135030259721961516) (lf 7315628107) (lf 7315628107)) (node (lf 16711983273) (lf 105014366961700) (lf 16711983273) (lf 16711983273))) (node (node (lf 1220629) (lf 3260781) (lf 6567779561946705330196) (lf 1220629)) (node (lf 3020234769) (lf 702645109048705048) (lf 3020234769) (lf 3020234769)) (node (lf 5704933445) (lf 963886874261880896) (lf 5704933445) (lf 5704933445)) (node (lf 16577880275) (lf 1099000916571226162) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 1116976278524944408) (lf 8707628904894762926116) (lf 12550627475)) (node (lf 9076653869361651925158) (lf 8265123213309972791320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961242) (lf 105014501302310) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 1098987173548294214) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 801715505831755784) (lf 4630585349)) (node (lf 1400995) (lf 1117005970372755534) (lf 9003074055346641010738) (lf 1400995)) (node (lf 1630403) (lf 7896161319033439420456) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 6789203536828359393292) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 119852807585808) (lf 8707854102468317904964) (lf 129205167022219)) (node (lf 1695823) (lf 8265105211006091182126) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 860288695038050342) (lf 16846250187) (lf 16846250187))) (node (node (lf 117108525703317) (lf 3219847) (lf 9002812830075578630164) (lf 117108525703317)) (node (lf 12282388627) (lf 927825091356885016) (lf 12282388627) (lf 12282388627)) (node (lf 121510330785989) (lf 8043735292514105196622) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664576213) (lf 1062950674377728056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663780156267462668) (lf 963877533915988008) (lf 7305793448880598712356) (lf 85837127663780156267462668)) (node (lf 11511308765289750265880) (lf 1080949679992438812) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321755) (lf 1004393985495842824) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 1098989367538212938) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 882780299124572168) (lf 13221798021)) (node (lf 56628540203047) (lf 1008926174237950042) (lf 8707773031077955321912) (lf 56628540203047)) (node (lf 15503843527) (lf 1116988373152940076) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 1004413777510744084) (lf 7852564549) (lf 7852564549))) (node (node (lf 5301739535) (lf 3408207) (lf 7231970430594467725324) (lf 5301739535)) (node (lf 4094009381) (lf 117653516058640) (lf 1098999263142838352) (lf 4094009381)) (node (lf 6510223439) (lf 1135007169977516086) (lf 6510223439) (lf 6510223439)) (node (lf 138554371817700) (lf 1062954526560845862) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12282159251) (lf 107214061027344) (lf 9002857866071852417044) (lf 12282159251)) (node (lf 16443138213) (lf 8043600154838469885976) (lf 16443138213) (lf 16443138213)) (node (lf 1761367) (lf 9150666037728258162766) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1099000917242314812) (lf 16712130803) (lf 16712130803))) (node (node (lf 121508719730829) (lf 878301994572759086) (lf 9003074047650059616292) (lf 121508719730829)) (node (lf 67623924949035) (lf 1116978477548437532) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 74773166686216) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056887) (lf 1098993770618060882) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1122313) (lf 3260711) (lf 9003074032256896827400) (lf 1122313)) (node (lf 31338833174565) (lf 819738698689216528) (lf 7453376421863937851452) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 136347495432236) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023655) (lf 860278799299035172) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 3440987) (lf 7748524300655548481548) (lf 1204243)) (node (lf 855780147877691534) (lf 1117009263874179088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020456222074355730) (lf 1116994970222854202) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1974385) (lf 1062954526829281322) (lf 1974385) (lf 1974385))) (node (node (lf 101715094446217) (lf 878297595049787416) (lf 1098959680724140052) (lf 101715094446217)) (node (lf 1098981675118133396) (lf 7822347312344609701912) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8120967255) (lf 9298140915524447191126) (lf 8120967255) (lf 8120967255)) (node (lf 16712130745) (lf 1062957277017636932) (lf 16712130745) (lf 16712130745))) (node (node (lf 1564833) (lf 1116999922186387510) (lf 8117414162626811232298) (lf 1564833)) (node (lf 33539064438813) (lf 9150566931048665137180) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703452) (lf 860278797688422412) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023647) (lf 7231754255613330292744) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 8707601867903835865096) (lf 1204359)) (node (lf 6509830161) (lf 138546787147840) (lf 9002893911361545863218) (lf 6509830161)) (node (lf 516143) (lf 9297996775047603634216) (lf 516143) (lf 516143)) (node (lf 843877) (lf 990868890211549196) (lf 843877) (lf 843877))) (node (node (lf 2885902347) (lf 3506491) (lf 738667310071709708) (lf 2885902347)) (node (lf 1400875) (lf 963862685005709328) (lf 909834882237677636) (lf 1400875)) (node (lf 7315529797) (lf 819750793988456494) (lf 7315529797) (lf 7315529797)) (node (lf 1974441) (lf 1004418176631062564) (lf 1974441) (lf 1974441))) (node (node (lf 10182981046451145187346) (lf 3178869) (lf 7748371182666264117268) (lf 10182981046451145187346)) (node (lf 7583670289) (lf 9150287705672744402968) (lf 7583670289) (lf 7583670289)) (node (lf 46734814781461) (lf 981902372551442496) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1004410481391730744) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 107212853215260) (lf 7453286336677250744356) (lf 14698373275)) (node (lf 1515577) (lf 9298167903037351002136) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 107764958093380) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 111057050402890) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 7231952413996934955016) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 1008922875703066708) (lf 8707709980683172020280) (lf 10773348923201055662114)) (node (lf 11953940565910645915652) (lf 8265105207707556298792) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892547) (lf 828743701672427540) (lf 1892547) (lf 1892547))) (node (node (lf 1946296333) (lf 3342661) (lf 801717704855011340) (lf 1946296333)) (node (lf 1053944578863022218) (lf 138546786959376) (lf 1098987168514834502) (lf 1053944578863022218)) (node (lf 100949364644900102929465414) (lf 8855446057362144362542) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 882796792805621798) (lf 1941613) (lf 1941613))) (node (node (lf 10537312389) (lf 3506557) (lf 7453313349478921994260) (lf 10537312389)) (node (lf 16308920467) (lf 1080947480969183256) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 8043744299713359953998) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980582645) (lf 882810542942093372) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572230805) (lf 95668450738220) (lf 8117450188125295378468) (lf 121506572230805)) (node (lf 16711622839) (lf 819740898383806492) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 860288693024784392) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 120959097602128) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4764803079) (lf 3408159) (lf 9002893888271801679880) (lf 4764803079)) (node (lf 100617059377319) (lf 1135026965952036954) (lf 1098979471933440056) (lf 100617059377319)) (node (lf 127008023109831) (lf 1080963973643681836) (lf 127008023109831) (lf 127008023109831)) (node (lf 2007269) (lf 945860935041040404) (lf 2007269) (lf 2007269))) (node (node (lf 5301723143) (lf 3162451) (lf 7748479264659274694668) (lf 5301723143)) (node (lf 7315365933) (lf 136347495432208) (lf 7315365933) (lf 7315365933)) (node (lf 53331750412305) (lf 9150512902146787754038) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 1099000915765919782) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429905047) (lf 113260637044752) (lf 7748515297854340235284) (lf 14429905047)) (node (lf 16443220153) (lf 837753097870065688) (lf 16443220153) (lf 16443220153)) (node (lf 5839052823) (lf 8265105231896812109908) (lf 5839052823) (lf 5839052823)) (node (lf 16577880279) (lf 909834883244310596) (lf 16577880279) (lf 16577880279))) (node (node (lf 8117414157133615939724) (lf 954870335063883822) (lf 7305757421183091310630) (lf 8117414157133615939724)) (node (lf 103916399583387) (lf 8265069172313467502620) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 1004418174752014344) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 1062972122370768988) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9740061023700435124228) (lf 3260715) (lf 6789068428839538032652) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 1008889885857349648) (lf 909830484191166524) (lf 31338833174537)) (node (lf 1053962173398212802) (lf 963886874261880876) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 1004400584444756004) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570256915) (lf 3318163) (lf 8117477196528920117260) (lf 5570256915)) (node (lf 8781505959233624260750) (lf 1080981565829988368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133605361361107) (lf 8265105217603160948794) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 882810542271004722) (lf 17248952557) (lf 17248952557))) (node (node (lf 828750302635278484) (lf 107212584779800) (lf 8707854076080038838292) (lf 828750302635278484)) (node (lf 65424767508531) (lf 8855364980474223640600) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510256153) (lf 9150666042126304673878) (lf 6510256153) (lf 6510256153)) (node (lf 1153058410315284664) (lf 1098986069003329604) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1564827) (lf 1008913531397734458) (lf 8707854088174666743850) (lf 1564827)) (node (lf 68723839311917) (lf 9298275991627431346204) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 1004403881369075724) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 8707493781512778776584) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 286725) (lf 8658067521) (lf 7231790284410349322248) (lf 286725)) (node (lf 1564815) (lf 113262784528448) (lf 9002839868166017318962) (lf 1564815)) (node (lf 11658900734477227884572) (lf 1008898681950535720) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1827031) (lf 1004410478438940684) (lf 1827031) (lf 1827031))) (node (node (lf 10268778631) (lf 3309875) (lf 7748299120674179547148) (lf 10268778631)) (node (lf 101716168335525) (lf 85766202163216) (lf 1062952873400860732) (lf 101716168335525)) (node (lf 5436432453) (lf 1080981565829988396) (lf 5436432453) (lf 5436432453)) (node (lf 16175128745) (lf 882810541331480612) (lf 16175128745) (lf 16175128745))) (node (node (lf 14161191059) (lf 3490145) (lf 1062926485121794060) (lf 14161191059)) (node (lf 4362461225) (lf 1080987063388209168) (lf 4362461225) (lf 4362461225)) (node (lf 8929206034056162730178) (lf 9298276008120105762874) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896947) (lf 97862910869554) (lf 7986896947) (lf 7986896947))) (node (node (lf 3959660571) (lf 963877532842246168) (lf 747687703466000420) (lf 3959660571)) (node (lf 101717107957927) (lf 8855392002071987912728) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248285167640) (lf 9298167939321234718810) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16980599027) (lf 108858027147334) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3260675) (lf 6789167505832317108232) (lf 1335443)) (node (lf 123156108116120) (lf 963883583041880142) (lf 7748542335944778924082) (lf 123156108116120)) (node (lf 96718788228421268288241696) (lf 1116985074618204200) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 1098983321835044876) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3350935) (lf 747674509326467084) (lf 11476770955)) (node (lf 90067113590792198824411146) (lf 95660598984720) (lf 945863679390908484) (lf 90067113590792198824411146)) (node (lf 7315628101) (lf 963865983540789294) (lf 7315628101) (lf 7315628101)) (node (lf 7315742763) (lf 1062972118612672548) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3252619) (lf 765693305882492948) (lf 10268876947)) (node (lf 1466419) (lf 7895963151853741735960) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 1080987063388209216) (lf 7852433477) (lf 7852433477)) (node (lf 13724936103172250681444) (lf 101161445752888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 33537050976269) (lf 1008895937198424092) (lf 8117396144929766834212) (lf 33537050976269)) (node (lf 66524279136297) (lf 756690503600504860) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 1004379691844468744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 990902981514461258) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 7305757404690416893960) (lf 11074084997)) (node (lf 15369314469) (lf 981902379597906006) (lf 8707746009480191049784) (lf 15369314469)) (node (lf 47834057990151) (lf 9298167911833444024360) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 882810540257738772) (lf 1990851) (lf 1990851))) (node (node (lf 85771370446980) (lf 3342663) (lf 7231952416195958210572) (lf 85771370446980)) (node (lf 7315234859) (lf 1080959575597105168) (lf 8707809069770579001418) (lf 7315234859)) (node (lf 131405532717199) (lf 9150422830154240180278) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824881924623630630956) (lf 1004413778718703654) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3691192343) (lf 3441023) (lf 9002839851673342902292) (lf 3691192343)) (node (lf 12416606373) (lf 7895990173451506008088) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 8265123242996786741326) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 945860937725395004) (lf 16980549845) (lf 16980549845))) (node (node (lf 121506840682645) (lf 117660831105068) (lf 8117477209723059650596) (lf 121506840682645)) (node (lf 16711622809) (lf 8264979100320919928860) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 882780300131205128) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 134148203995216) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208302727) (lf 3195173) (lf 990866690986868744) (lf 11208302727)) (node (lf 6715398561535624495238) (lf 1117024662070427760) (lf 7305793462074738245692) (lf 6715398561535624495238)) (node (lf 1613961) (lf 1080966172666970156) (lf 1613961) (lf 1613961)) (node (lf 15906676901) (lf 1004423673115541524) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706439) (lf 3342675) (lf 882782498147827724) (lf 13892706439)) (node (lf 59927477723149) (lf 1008919572671741968) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 8265123229802647207990) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 1004410480452206634) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410057) (lf 123156241842192) (lf 9002902902068126203924) (lf 3825410057)) (node (lf 16443220133) (lf 927825091357048856) (lf 16443220133) (lf 16443220133)) (node (lf 999917328870719638) (lf 8855446078252865290324) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 945863679390810175) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 221199) (lf 1116999921649516590) (lf 8707773021182350671910) (lf 221199)) (node (lf 9224227824150620029082) (lf 8855392004271011168284) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 1098983321566609416) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105567) (lf 1099008059235991647) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8657969249) (lf 8707529810309797806088) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 119859854393408) (lf 8117414167024857743410) (lf 2214830097)) (node (lf 139100906021021) (lf 6862972514117985091624) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 105012756348940) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 11342520453) (lf 3506487) (lf 6272631652368769122316) (lf 11342520453)) (node (lf 12416524455) (lf 1080949679992307728) (lf 8707854098070271393852) (lf 12416524455)) (node (lf 6241738821) (lf 1135026961187029036) (lf 6241738821) (lf 6241738821)) (node (lf 1974501) (lf 1004411579561197604) (lf 1974501) (lf 1974501))) (node (node (lf 14161240211) (lf 3309923) (lf 8707854071681992327180) (lf 14161240211)) (node (lf 7583834159) (lf 1135039055815114768) (lf 7583834159) (lf 7583834159)) (node (lf 8929206034056095482002) (lf 1008919572671742016) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 1004423675128807474) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361547) (lf 1008913529116033048) (lf 7453250307880231714852) (lf 10537361547)) (node (lf 100617327796375) (lf 8855401009271242670104) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626206978123) (lf 122604673818632) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 990900782491205702) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 872488965) (lf 3350935) (lf 9002776794681489833992) (lf 872488965)) (node (lf 417827) (lf 1080977171206242382) (lf 1098976173398556722) (lf 417827)) (node (lf 614467) (lf 8043708250025619996712) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1004392886789505044) (lf 1892581) (lf 1892581))) (node (node (lf 11476885643) (lf 3506497) (lf 765688907835981836) (lf 11476885643)) (node (lf 102816082649227) (lf 113254932512784) (lf 8117513256112264724548) (lf 102816082649227)) (node (lf 12249124504285802479684) (lf 1135002771931004974) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906726091) (lf 860280998456541222) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408787) (lf 3506553) (lf 801722102901522452) (lf 14295408787)) (node (lf 11289920813158002606098) (lf 819738698689380376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51132995510293) (lf 1135039055815114816) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250566740) (lf 990896933730746424) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85837127537679366701088780) (lf 92369915838504) (lf 846766895268331556) (lf 85837127537679366701088780)) (node (lf 66524816023577) (lf 85766202294300) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 860277697908342792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 1062960569982378058) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221601413) (lf 3490073) (lf 8707709954294892953608) (lf 13221601413)) (node (lf 30239321546759) (lf 1080981571400237142) (lf 8707755016679445807160) (lf 30239321546759)) (node (lf 12027736550504384708614) (lf 954858784151683116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 1004411578487455764) (lf 7852630117) (lf 7852630117))) (node (node (lf 10470137988) (lf 3391821) (lf 7748461250260765179916) (lf 10470137988)) (node (lf 33538124898317) (lf 102258876825616) (lf 990907372917112912) (lf 33538124898317)) (node (lf 1071978770998050958) (lf 1008906378532094006) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135039063399416036) (lf 1004418176765280294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268893319) (lf 10939105296) (lf 7748479269057321205780) (lf 10268893319)) (node (lf 12685041813) (lf 819738699360550936) (lf 12685041813) (lf 12685041813)) (node (lf 1098995421161226388) (lf 8855446074954330406990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147479) (lf 1062954528037240892) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386137229) (lf 131954482479148) (lf 1098968476817162276) (lf 103914386137229)) (node (lf 33539064487979) (lf 954848888547180572) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 909801897895477256) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 1004423677276291154) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208417415) (lf 3326245) (lf 9002956938666584981512) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 756688302966505488) (lf 8117450201319434911804) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 117653516058668) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 1098983322371915796) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3342681) (lf 9002893890470824935436) (lf 5435957261)) (node (lf 61026049810471) (lf 963886874261880848) (lf 61026049810471) (lf 61026049810471)) (node (lf 102157552558725185994768402) (lf 954865381221597242) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 93464864358442) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094462601) (lf 136352529055760) (lf 8707773011286746021908) (lf 101715094462601)) (node (lf 1098981675520901284) (lf 1080947480969347096) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 6510272597) (lf 8265123247394833252438) (lf 6510272597) (lf 6510272597)) (node (lf 8121131065) (lf 990899682979577924) (lf 8121131065) (lf 8121131065))) (node (node (lf 1319067) (lf 1008913531129298998) (lf 7231970447087142141994) (lf 1319067)) (node (lf 35738222026797) (lf 8855401011470265925660) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008927827197329564) (lf 666609717040283660) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056415) (lf 6567671468958578475016) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 6789140484234552836104) (lf 1335429)) (node (lf 4362346521) (lf 131954482479168) (lf 882803388868755506) (lf 4362346521)) (node (lf 532543) (lf 819747495453573160) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 945832893937762316) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 2885787659) (lf 3309881) (lf 7231862344203410636812) (lf 2885787659)) (node (lf 11342749833) (lf 783718697226534928) (lf 7748524331441874059332) (lf 11342749833)) (node (lf 6241738765) (lf 1117024657037197356) (lf 6241738765) (lf 6241738765)) (node (lf 1876137) (lf 90166329475108) (lf 1876137) (lf 1876137))) (node (node (lf 46731190542357) (lf 3285391) (lf 6789140490831622602772) (lf 46731190542357)) (node (lf 7583670313) (lf 7600761203478323494936) (lf 7583670313) (lf 7583670313)) (node (lf 7852433491) (lf 1080980466318344256) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 860290895269298232) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 1116999920173121560) (lf 6789203550022498926628) (lf 14698111123)) (node (lf 9076653869361651925142) (lf 9150566928849641881624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357895706) (lf 105015306608690) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 1098987168514957382) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 7748434226463977652232) (lf 1409392645)) (node (lf 1466531) (lf 1135020366734786638) (lf 7231970454783723536440) (lf 1466531)) (node (lf 1663171) (lf 8265096200508301541416) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131))) (node (node (lf 1155085) (lf 3195205) (lf 6936777489418304241676) (lf 1155085)) (node (lf 837765199679471754) (lf 123151745122320) (lf 9003002007648207601732) (lf 837765199679471754)) (node (lf 44535523139655) (lf 8855401021365870575662) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268876933) (lf 3375485) (lf 6936804515414115024916) (lf 10268876933)) (node (lf 16308953267) (lf 954846689523761176) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206611) (lf 8265096221399022469198) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549875) (lf 1062972119954849848) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127663781805736230924) (lf 1008913530189774888) (lf 7453367401470543560740) (lf 85837127663781805736230924)) (node (lf 11511308769138242289688) (lf 1134992876326191132) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725987057755) (lf 860280996443275272) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180221) (lf 1099000918181838922) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7748515291257270468616) (lf 7231862348606289805445)) (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 945857082321141816) (lf 88859811120685952419553314)) (node (lf 13893165191) (lf 1135002771930857516) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 105013293219860) (lf 7852564517) (lf 7852564517))) (node (node (lf 3154239499) (lf 3457359) (lf 7305757406889440149516) (lf 3154239499)) (node (lf 3020201997) (lf 119852807749648) (lf 1099008059235991632) (lf 3020201997)) (node (lf 7583965263) (lf 7896134305132256542774) (lf 7583965263) (lf 7583965263)) (node (lf 138554573168868) (lf 1062940778773078054) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 14429642899) (lf 107214597963792) (lf 7305793440084505690132) (lf 14429642899)) (node (lf 16443138197) (lf 8264961083723387158552) (lf 16443138197) (lf 16443138197)) (node (lf 5839151175) (lf 9298239990318203011150) (lf 5839151175) (lf 5839151175)) (node (lf 16712130791) (lf 891820491177246788) (lf 16712130791) (lf 16712130791))) (node (node (lf 6936696433977169445004) (lf 95668450885678) (lf 9002812839971183280166) (lf 6936696433977169445004)) (node (lf 94905178124558541550665754) (lf 1134992876326354972) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 122604673957896) (lf 8389369885) (lf 8389369885)) (node (lf 1056879) (lf 1098993765584724050) (lf 1056879) (lf 1056879)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 6051198665889813790732) (lf 22541666230281)) (node (lf 22542605918217) (lf 83567178874896) (lf 891816085681651772) (lf 22542605918217)) (node (lf 129207314800843) (lf 138546787123244) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892551) (lf 1004393987374891044) (lf 1892551) (lf 1892551))) (node (node (lf 3422724115) (lf 3473755) (lf 8707754992490189996044) (lf 3422724115)) (node (lf 1071961176664260774) (lf 1135023662652096528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410953392339) (lf 1135009369000771642) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584194641) (lf 1098983323848310826) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715631349897) (lf 878301993096364056) (lf 8117513229723985657876) (lf 101715631349897)) (node (lf 1098981675520786580) (lf 7896134288639582126104) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 6510272537) (lf 8855446079352376918102) (lf 6510272537) (lf 6510272537)) (node (lf 17249018101) (lf 1062957271447494724) (lf 17249018101) (lf 17249018101))) (node (node (lf 1826977) (lf 107214866481210) (lf 8707709972986590625834) (lf 1826977)) (node (lf 68723570860077) (lf 9298140883638609985564) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471708) (lf 860280996711710732) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023615) (lf 7453115184498247565320) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1597575) (lf 17248952545) (lf 6789149491433807593480) (lf 1597575)) (node (lf 6510092321) (lf 138551552344128) (lf 7453376416366379712562) (lf 6510092321)) (node (lf 1564859) (lf 927833887450071080) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1004423672578670604) (lf 876645) (lf 876645))) (node (node (lf 5033517067) (lf 3522875) (lf 7748371178268217606156) (lf 5033517067)) (node (lf 32438747504683) (lf 1008898681950502928) (lf 7748542345840383574084) (lf 32438747504683)) (node (lf 5436383245) (lf 7822239238048180518958) (lf 5436383245) (lf 5436383245)) (node (lf 2039977) (lf 990896932388569124) (lf 2039977) (lf 2039977))) (node (node (lf 10182981044251920580612) (lf 3195253) (lf 8707601874500905631764) (lf 10182981044251920580612)) (node (lf 4362412049) (lf 9297861658262689251352) (lf 4362412049) (lf 4362412049)) (node (lf 64327135158293) (lf 1008923970718318656) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 891817741928415288) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8043618171440365453450) (lf 927831143905607708) (lf 801730898994544676) (lf 8043618171440365453450)) (node (lf 35737953558569) (lf 9150666008041444212760) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003542139083) (lf 115461539487826) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 122609103142986) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 7453313342881852227592) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 1008922877850550356) (lf 7453367412465659838520) (lf 88255274378863047984037892)) (node (lf 14295801989) (lf 9150548923247225389096) (lf 14295801989) (lf 14295801989)) (node (lf 1892515) (lf 1004403881905946644) (lf 1892515) (lf 1892515))) (node (node (lf 3020038157) (lf 3162439) (lf 7748434228663000907788) (lf 3020038157)) (node (lf 8633913991695749628042) (lf 95661806960656) (lf 8117513257211776352326) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 9150593962542034059310) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 1004410480183771174) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295474325) (lf 3539325) (lf 828743700665794580) (lf 14295474325)) (node (lf 133603213631667) (lf 1116976278525018136) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 8265105228598277226574) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712114405) (lf 882808887433527356) (lf 16712114405) (lf 16712114405))) (node (node (lf 103914386186381) (lf 10939269164) (lf 8707745998485074772004) (lf 103914386186381)) (node (lf 101717107875993) (lf 7822239228152575868956) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389369947) (lf 1004403881100640264) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527069) (lf 120952655151184) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617368583) (lf 3440927) (lf 891787498379329544) (lf 2617368583)) (node (lf 96218610196615) (lf 1080987066810892384) (lf 8117513249515194957880) (lf 96218610196615)) (node (lf 8486466157489704943750) (lf 1116992771199516716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876165) (lf 945837291984273428) (lf 1876165) (lf 1876165))) (node (node (lf 5301985295) (lf 3195219) (lf 8707709956493916209164) (lf 5301985295)) (node (lf 7315234829) (lf 138546787123216) (lf 7315234829) (lf 7315234829)) (node (lf 62127843434513) (lf 7896161326730020814902) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449927727) (lf 860285396771553322) (lf 7449927727) (lf 7449927727))) (node (node (lf 1253401) (lf 113262784528400) (lf 8117450179329202356244) (lf 1253401)) (node (lf 12416491669) (lf 7896044216647034552344) (lf 12416491669) (lf 12416491669)) (node (lf 135804116164807) (lf 8855401042256591503444) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 1004413780731969604) (lf 16577880247) (lf 16577880247))) (node (node (lf 8117414155484147122316) (lf 963877534318641198) (lf 882796791798988838) (lf 8117414155484147122316)) (node (lf 138001394393259) (lf 8855364982673246896156) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 990896930509520904) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138689183988937637950) (lf 1098999268176199772) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740061028098481635332) (lf 3162419) (lf 6936642381429482881036) (lf 9740061028098481635332)) (node (lf 3825541157) (lf 1080947480969019408) (lf 7748542341442337062972) (lf 3825541157)) (node (lf 981897982089117834) (lf 1008922871206674476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781959) (lf 860288694903832612) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570453523) (lf 3375457) (lf 8707773006888699510796) (lf 5570453523)) (node (lf 3154485289) (lf 1117010363385823248) (lf 3154485289) (lf 3154485289)) (node (lf 120410819158163) (lf 9150548933142830039098) (lf 120410819158163) (lf 120410819158163)) (node (lf 140753663541484) (lf 1004410480989077554) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 828746454143238280) (lf 927831143637172248) (lf 9003001981259928535060) (lf 828746454143238280)) (node (lf 30239992635415) (lf 9150512885654113337368) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120868889) (lf 9298239994716249522262) (lf 8120868889) (lf 8120868889)) (node (lf 2056315) (lf 1099000917779185732) (lf 2056315) (lf 2056315))) (node (node (lf 1826971) (lf 1080966176089964602) (lf 7231952437086679138354) (lf 1826971)) (node (lf 68723839311901) (lf 783718697226567720) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 860290892316508172) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 9002641686692668473352) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p34860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec491542781ee3062a12c8491245508e035941904d550863328440a83f1b24365864aa83b01cc341845ea83708dc3c687870685506607280e1005510f6215843ca82f006431a80cea82b10843ad8151072d185e2f28616a8270c5418b8adaa823145c295852722b9142e21c850aa81f054c9f8540d8462011c9ef862f019d502e118867927120044136540984220fc4a03c18703615016109890b036221664598858a8070ac41f253ff8af615c461e500d8afe15ec2b88b8c969f1b94371864a96472d3c8068b2507462c8a806c3af0752305a5a7c3b1074e0eb45a741ada7fe40340d581ad1fd5403680681a71ff5500633c86a0a7ff40147f981a920994ff60228092a7f7192c350824926ad440624884ab22014e8e33693a2a7f321fc45a53f7a2c6146495953f58fc61fac3e34c19885600fc08f93a50879142e38e850a96b730645ad53f3887210cc2a753f18c0e1d8422c856a8a17044428553ef94360fc450053ed886e1ae432553eb8c06089440c861687cf107c1f353e983de07e40bc4cd3844a185a60cccd307560e8460c4cd3984e0e9466953e780aa11025adcb5b16560e7c5b853e5a7b208840fc81daa7c7041c286401f8032007c04953e1868600ac157819907d14f7e033826ca7bb18143038506a7b71a0433e87fc865f08bc19753d9844205e29ebc42515ba34b49eac31119594f4e21c81070a154f463c683e6a6af205c9ab53cf8872142a9e6c667019d20de47e8836a79708cc33c826887d3107c1f453c9883e1e341f453c78d7202cc15e42fb88460bea9e2d3c521560b1c86f53c585ba0b0c85952f185b64bc29e1c2f727831bc4376864aa77f155c2c353bd845a025c156461b903e186a9ddc16702c641f29dcd3b9277643ac248910ea7774ee49dd848f21d94eee24a93b9a1fe43f425390e4a76f128c24f848d2541449607780f11fe1409e813816322494ed60a98568a767125c24992b4a76307bc0fc817aa75f08b404f82ac917723f445d53ad83de07e40c053ab81f200f428f932927534c8c08f484991fa21229d3c3b10e554e9645e884b914e212a9d1c055019d4bd634192f4a743196c33c8248a73f201c213539d8bf6203c273860ea7371c1429580f7023e0cbc9ccc87f10814e5e12488150ff94e5621a86090c0e117a9c9c7750ef61ff29c8c1630a56047a43fc93310fd060e0c192ab0caa4b5a0c1c64f0ca24ab20bfc17f03e2060a9c7c13b0aa54e36088850e8703106c1c0538b906622da9c4c661019d4e1e21a806d01d2117a9c2c661270701340675381815211fa9bfc193031e11fa9bec02b031a082a9bdc5fb0c1e06bc9bcc90110a724ec429537782a60602124c7890f0e192a067c2310491032e0658013019d09ae119826aa6eb02a424052f584664bd29b5d2c525564dac94e52c5a58a124c2489106a58b4b1425590f8a6e71ad4240847d00461e3c325537184ee4732831d05520d21244831536f8cba1de4350536d8312165a9b5c4990922439a267c60901d2133a9b4c0a909054d9e3c784fd0b554d9682a906909563fe29b1d363255612a48835363894e12b48735361a20a4b4c25592a8a6bf196c35786d0a6bb22bc483c909120d4d6e025810300554d6620f879526af1b8c3fe53558c06179c30b41e18c0a107c3cb87fc83bf077c0f781e0a6a714cc07b8120a6a319c4030844ea69f08fc9a6c07d2697219c419c93510654d2637486fe848308a44328240a68f1e343fe534583aa03329a1c8170f8d4d061148240a67f208c45a5333845200e4999533d84520b241214847844205f2414c8b91052211c090533b818a06e40e2820a9227249c48953398392031299bc7a10e594cd641489210e594cce1728242a6631d940ae8396a65f191c3198440a65b1bf437d87fca657147c07c8120a653195c12153278eca05742b4532582424c8e4359321922e211a3b9c7730eee1ff298fc6e70dfd4c7637482faa6371e2c2d55319a6320b6416b8ffca6333fb416f901ca62f029c062531583ee07c42b487fd09f21adc32553138c06186a987c437261d4c4633c828f071601bc136530f8d7202cc240530d86ce0d3489a530b8f2a0f92003c007000a4c2a081c1030202082a267c6f3099d0be621182f8a327182437984d28fa30b448c947cf8f9e1f843e8530b8e0a0cba984c151077605e2981c609099d232643b88c591fa231245fc9331191208e41188be91a3246c46848e388664c0a43cc93310f122660a9820a905f20bc44c48c19052238a442c8291109209641288c090e721cc49a8880a60f00cc017909ca60b24d443953038cd2151c22042f588460bd2980c46121e521c6499887090f7249c43d483f920a246c41f46d782ae056c01546d38dae18c436952ff82b2055401552fd829e053401552fb8f16064c2d552f98d8a02fc25952f78cb61bfa97ac07304d94bce16c82d7058242ca8ead1d505be428a978c2df058a47da977c57d0af615bc5c841dd83e207e40ee5253a5de49142499252a5df125c254923ea5db063c0c98482a5d74bac92a84ab247d4bae24c8493248d4ba62559268a5cf07cc0fd81dc847f08a411f52e58fd21f840c883e693cb279450b895b062227624f2d2e513ca0c344b652e5861e0c944aa52e380d601bc10552e1861e0c9456452df809e11028bbc5150a4245da96ec21f084d) (ReplayFast.packedGroup 6 0x34063c187811a0153063f187e5296d52fea3181b2913b215c44e5465830e1e0ca3281b2a97b518c3d554bb82a64deaa5cc1fb0b5952de12e82fb04020e62a5ac4f7264d504e0749412a907088ca4154b3809e5082a49c41f292552c60228063005552be0318092a95b206498954ab88ae1342a54c2cd23e5529e4798900a94b06cca51c857115d51d6a3a843ca94307cc98945e9903217a2a42c1872909527e0c6818f005552760a9856aa90b0fe4a4253c983224f22a4dc7e30fd61f32a4cc75d0ff9525e23694958dc212faa49c79107ce1c5e38b87fca9231f9417d548f8f2a0fa2a46c2210301522e3c585db0f9952262e788050c1d521e0c394858f060f62a41c81f0c31520635882b89133181c44c547f8f5a51f649088aaa8f704c4092802aa8f31f843f285ad0b564f1c27f941905f151de17a82fb0dda0af2a3ac86f117951ce1008178a8e31e142368596a8df4bfc1cc546d8f2e16baa35c151072d51a602580c686831e440ca834107d5514635f88030bae06243c0846d0f5a51442cb546791e22142a32c7ad28c7216449f546183161e141ec545f83e608040bd545d82a20e62a2dc4550c95516640285cb0d8a4f0e9e1860ea8af19e4135545584464c4aa29c1930b59079e0f386db097d5146453893ca89f06743cb85aca89b114c266544b822e06c2a24c45309a2511e3f9856aa88b0f6414e82f88bd317a4a1e535da6ba183aa21c15102f950ee409943aa88302a4066537983664de4307543f844a4c4aa1ec2230c3150ee1d588b2a86b06243c084eb0b29508e37482f8a8271bcc17c5403918222e29fbc7810b294f861008180a7871eb44908900a76704a40be4065905a23fa031c06300ca082a42fc82b10bd4eae32d86a0a74307b4487539f8dce13429cdc01b01254e4632a942aa6f7114c2b553738f0224ca9b6d317018a038417a53638dd20bda485c89f12154d8649087aea62b08d498a5357846e4f8299dc04b26754d4e1199434a67b108c9e15339845e4e6a994c21326f54c361199422a5bb50449fb4b5b80624e42591c657266d252e9b193608c2f180c30b49498626504a4a3c4232805251624c93b292871e249ab494196462d6a49dc233274124e620b939e926b08a49d549338bfa4db2493c03d2651246e32b933c9213010c99c48fd886e4dca47cc03f26a511d61b2930c865b08bc196423b845208ea154c22d05510ab611682ac855708b4155442f885e11d2307c5fb0c1d11262168448889f10b4227438388360e0a12dc22b04b5095e115825684b308ac12c438588360e1211ec22904790a9e11682a6848708a41214331845e0cc2459c41725b9109e20b842689e310c4278444b885a112a226c42d08991146216845089db10c427644f5886213d2277c43109dd164e2fe85928b2f17f42cb44bf8c0212fa42dc8b310b5028645980a0916322cc458489f9166227a0f6c90903d9215e484885691b3242446c48a7921223e2427c909109d003e453800e90df229c4374839914e20e2444c8a7111120ae47e882a91cb23f447249199236246246bc91b11ad248649d893891e724ec47948cf9276233a431c94310c520b64a1882c91e3250c47848d39286234a44dc9431135222e4a1888a922f245c49048ed922e23b2451c9171145225648b88949197249c465483d924e20f2475c93511d5224e49a88928c5b24cc31648219266208246ec93311b91f7e4a487de922325143ef490f92961f7a486c9470fbd218e4a087de8c5b24343164861922218b242fc90f0c5907b643081ec90b7218c0f6483b90be07b2416c85b03d9028641d80a0801f20b4007482b9056003a413c827001d2086410800ea873014c2a1844087af10641eb43d988320f622cac5fd0b2912f630084bc8983180426044f3886213ca8bbc52922ed50862199420a81b0a24a06540b8516502a98dc6052635186e301861a99a7180c66953df84664f7a96fc43325bd4f9e21993e6a76b181c9da53ed846a4fb29e8c41f27a14f8e21c93e2a73b08749ce53af8d524eba9bfc43726fd4e0621b9380a71b1c749c65369886e4da2999c65326654d561119354a6eb10dc9ba5351885a4d42997c04f265d4d9e3029366a63b108c98e530b883e4c2a97dc5e325f50bde21182f685fb108c17e44d38c12134a15bc235056d0aee11a82ba857308d415c541d886e4b7a2d3c6050b4d11062198440890b10dc242447f886e11fa23ec43708f9133630484cc8997182426544d18c1213421cac42107290e662108398873710841cd45078872141a1f5c41f07d50f9620f83e487c7107c1f1426d846609b2134c23304d109be119826e857b08d415e450f8872143a284c4390a11099e11982668adb181c2b6456b8c0e15aa2b4c6070ad10e4e2108392872f10841cb4343846e0d0a15fc235057d117e21a845e890310dc2404483886e120a286c4390a19159630385648acf181c2b345af8c0a16ba2d5c6050b5516a630285a88b5b18142d652ed886e4bb230ac6030c29184e30186128c33180c30c5415886a50721e0c3c1282950de3339382a7bb10e49ee53c7846a4f1a993c607264d4cc62109330a62308cc98848e380a6238a496c32f27320482426c92d109950d633c826c90bb21740f65433807e10f2a18c121285f4e9421e488d925a2232a16c06b041550ae3959429887a)) (q (ReplayFast.packedGroup 6 0x55663b68edb0cba4e9c73a83d3007a090c43688492a96047c09095592aca37d40d395679d720d740b28eb4aacb4e9c73a824310da22ecab1843d1d75558e2a092deaab3175c76843d58e0a0f54758554b81f203dc76695371d611db69d38e7507a600f4121886b122e21b4424876d2a963ac407b87050a564e9c73a803d08421cac08f876902be0f2c14c954f82c636caaa5d3a71cea0f4c01e824310d6245c43288dd07aa54dc766851f126a03e439589c18af213c23b6c721274e39d41e981151d6a0dcca9b8ecd126a05846d989c10eda37d2a9bc41f08425416088871d068527062338ebb093e3b22431c6af0d991db69d38e7507a600f43b682431d6a21ac48b8721022a0dcc1ea955c8edb14442998ebb0dbf197c96f43d5883e108438087030686044476643d39c62553c76a954b1c62553c76a86a52a6e0d3c75883691db61c149d38e7506b63ad41f68d950fe2107c3f4841508421fdc21180b7039e54fc2098eaf0f8e0b342d88c4d1382318462c8baf07aa0f4c1be81b510a2556432b82290eda0e9c431823d0dbe5412aa7d3a71cea553caa9956185823abaaa7d54f2a6e0da41ad87e90fee55663be8c74aa9f54dc1b48edb06b61dbc75a5537a74e39d420f84211d725544a9b8eb106920d5c0828eb51db60d0c32b87012a9e5564121886b122e55763b7872aaab34e9c73a80330082555eaab8db2aa9f107c210810506861c7476683570a2e3b6a352c6a70d4a3abaa9bceb92aa2553ca9b8ed52a97552c6fa5537aa6e3ae2aabc4671d7554deaa8841f18c2554ca9b5551a74e39d417182c92aad552e25684ab1da23aec32f954a99a334b41d48cd0aa9f107c630953f2a6d4e9e20f93a7009a54fc7579389052e553caae8e3106a60d947588eb9079e0b0c630554fa74e01349c482971b66556475a820303ea108c2128eb9069a0d941b395511d6238c40bc8edb00620584aa7956106020c645395547883e108caa3555d822a4e9ca9f8eaf2ab23ad4101841f03ea108c6d9817902c2551e5ae8b45053e2ccaa9fc41f0846551a9d3d53f1bea55741b28e31006e0d9c76d834d1d62556475a820303ea5544ab193a327123aec02386551b6605e49d381611649558ea9f955d06ca38c46fa95591d6a080c0fa82971b6605e40b080eb14ed54fea9f8df52aba0d94718803706ce3b6c1a68eb12ab23ad4aa8954f0c9e3b54aa982c51d5d55461b38edb06ca14ac718553faaba54fcab18df506ca38c401b83671db60d3475895591d6a5584aa8556386ca556475a820303ea108463a8c5907520e9c5998c05052e05e2a9fd53f2ab955861b38edb06ca38c4aac8eb5040607d432a8ebb27460a5c7648db302f203c4aafc16114e154fe1b395592a7d55766fa8eb92aba556475a81f503fa557c71881d7034e10945d7555f80a237d4aae95591d6a4e2414b8db3084a03ac556555d85ce0b3caab555b98ea0e8462f555983ea07f41ac8361068e0d7c75c8edb1d6238c4aaa8df503ae069caac8ebb27460a4c6d982db01d62a0aaacc1a70e0a03dc47c884110fe0cc425583cf2aaf3b54aa98eaeaaab0a549c25553883e108ca4055518a56553e38280f72a9a0cbc443887f1092247408f83af0e5555361d183a12a994e9e38280f72a9e0cbc443887f109224749d3811eaa9f0e941d3954d823e5094395554b895650e475d46a5883e108c35186a5057e02cc76253bd879e1a9c9de5549810603b47645547814e0adaaa2c05d089d550e01e811f26474c8c9a055418e1603fc278553f8fd21fdc3be553d84861caca9dc91710d554e676a82e51be954de1e78eaeaa6b19a4a99c049088154c6382872aaa5f1c449f1552d878e04ec0be552b88321e0c4315529911622a238dc23504660bda38bc71b0e2d549e01e823aaa4b02f410781b2aa471cd43a193c0aa4308940a986192a3f1f8c2b5551d8fca4c4aa8dc6b10d9954660fc85aea92b037ca4a5517920e229c30781e30b2d545601982830cae544e03f934b268154460ce87970b55543e40e877ca87b2074a1e550d830e1e0c1eb550b900a16dc30755098b6a11b426a92c2aa0f46cc140904eaa0b21bc43047df8df224643ef55038cb210f2a32c3f928c9540697f802b066a0e5aa7fc6d70ad54d6e053823526b553f63a883a90ee153ee8218163228953e61d481470ea20e0aa7bc2df05b2424a647d0d305ae46a25dbc5790afe35721ecc18707f21e0c1ec4bb19762323c2dc8bb6976316dc2e78bb0a9eb05742b653c38f024f0a965c18d03ad4a869dc8945254212ac965410b821e042c10554f389fe17ca5fbc5cb0b9a16d45fb54f189ee1592a77c12f005553b609f81d6a9d7172c2e685c517d153a611185e70c29539ea738b0909aa2baaa73c4e309b23542a55c5dd0c314bde07386e7295534ee3f087910f2a4bdc3254af59a76137457a54e5826a05eaa71c6f301d21342a70c0a729bf1ac415d53c9881e4f221ecc89b07b104e6072826505f504a609481390055537602180c4a9b713dc2b454cd8de65332a6cc2f504020e6aa6bc6b7057953563c087ac913b22740d854d382ba15aa9e1c80527855346a0c82faa99f10e421b85a8a99b03a417d54cb8322076aa64c4cf278e504a9d9d3b3030205fc09c92fca767021404592fd276600aa46dc85b11b5531e3f087e5298b16b4a61c1fb2605) (q (ReplayFast.packedGroup 6 0x1a7472b8dd302f6058c0758a7714e60c3c53f4ec1a69608fa0f6c60101be07b275cca75074629da758c4d11f7a3ac424b8f9a9d6b20dc6fac16300fd373621084231b99365621084231b2a3736220801104ce1a341374d95883e10842118df51b2a37347588eb527960a2c33c828f04de006c00e84810c820d0c1b94eb58fe207f429d85410b5537366ca87e903ea3ae430c8eb50912373275dc42108461a0c039826e9b9b394410181f508ce05ec6e6860d02c603c453e4eb99b2a37d410187e903ea10843fb84230a8214d49898569282a4f2c233828f0d3e05eca738eb90ede3cac6de8f231e3e38ec2ab8163096e2dda75ccfd51f663e546f380f10aae12dc5714eb59f4e398c6fa820303ea119c230817b1bbe3e3c0b184b701e229e26cacdf504061fc43f481f503fa1fdc47194390a7a18642d58569282a3ac46ca8fcb1f1e3e9c2ab84b71a7e13846a08eb50d32350a75ac42108463ae414793ca9b2b128c2448eb51b2a382275ccfdf0ede3cba75ac4a109123eb2758c421084639d623e847f1c6318e400d826e9beb1fec10384210846134422a845704dd365624482030fee15a40fe87f10b561fa40fa86190ff6081c3528fa126061834a0a8f810aae35bc2e085bf17da35ec0e787ca8d4b1abc9b440d78fe207f406b8e310d4a3b446ca8ebb00a63b2425084a309123b546fa8ec50cca02a43578441090614f42d54db38036031a6cac6a51da2126c76446a58d4a3aec76480d71c62127c2438df51d8a2826025882b83a25102352c0d707aa38c2204c16700fd0f5632f943881b751d412140d781ae036caab43d38b324da206dc0d701b6552c1e993a71cea00f4204886d1092046441b80d70a523aec64e8df5034e3ae41ae8eb508ce36cc141954887a7035c288852902c63aeca9a8db281af552c9d38e75007a20ac768840910ca21b4435887f1092245c090811f14120f5476d95672a66552c4158ed10812219443f886b122e4e9c73a803d10da2124090811f14120f5476d8ec11daa1a94434891307a6035c6ca841f082a108c1f883ff0d8e2044aa88eb506963ac4196870b0e121c1c0a38ecd070614dc4468ca30dba2432aa8d54b10563b4420493a71cea00f4436954f9092558aa99d54b10563b44204886510fe21ac48b93a71cea00f443688490242047c50483d51db63b0476a95331d72069c6fa8c9d1d761274764553381ae0d741a88eb51d620e8419743d581ae08441ea872d0e560ffc40383af1d72109c75a88ad068a223475894f9065d3b069d38e75007a552c4158ed1081221b4424811f0242219443f80d7083e1efc0b28eb506ba0d2c75c8eb107e20ffc1988cfb0e1614dc7664eaf8e020cc2504d3a71cea00f4aa5882b1da210244368849023e196475d84672a9d10261e993a71cea00f412186591d76119c20443d3a74e39d420f955107a63ae475782cd05963b546fa87c503aa104a415d3a71cea00f406b822910563b6c32b8a091d82249a504c82b1db60f549d38e750cae552c01e886d10d6212448b95609057552c9d38e75007a20ac6d9840910da2124090811f0356058450444099b664e9c73a84090502549a504ceb906ba3ad2415d3a71cea00f406b882b1d761964504886d04863b06189934094134e9c73a954b007a212409081ab094e3ae476a87c1141120ae2d88203083e1fa40fa87f70cd254cc3a3853b0c323b342b48ec1034220aa760d54b274e39d401e8121108223742318ec11d92155c30684ef0b7e35eaab1c165023d5586090872d0f322822aacc1d5083e1f0c20955578a563b6aa9cc5990bd94f66299843c9a3306843cc8412993b19a4ab14a1d87f231823b6c421084632741d48b4488134e9c2048e7481af4e9c73a80d7081355841e9d3a71cea54fcaa9953881af0f4caa593a71cea00f408a80d70c42196432b8ebb1db610243b6812110824c8446e886b2a4e28749ec8bcf0e8e34629ecd3a71cea07d40fe81db06ba559475a4d199da21fa40fa8bcf17ae14ec30c8ecd17a216dc2794a1d8a8231b23b6c409274e39d406b86571db6196475d864d07a61db45048ed12ac615046fa80bd15a528260d0841f105706ac2098eb88edb4e9c73a86531daa195c4158eda88134e9c73a80d70ca63b5432b8edb07a610243b6882b8f7e1f0476881ab1d711db60d085110fd207d42e98ed1262617da204d3a71cea035c32b8edb07a6045432686591d7610243b6835d0406555c599846727b11db60fa81fd03ae558c0ed4409a74e39d432c8ebb07a6045410181f52aae2c54233817a81b7149476840d7a74e39d41e9803d048621b443588a30eda3b6c32e955901ae55a406d84091d7210445d740db8a22036c75c81a71bea4b7c2948eba81b71f0c2e98ed081af2124aa593a71cea00f41148d95083e10542108423023e048410680db1a3633bc6528ccb14121cf40c381471a32035ca7c40db90924e9c73a803d2a96048408f820d0452365420f84150842108c3a087471a62287467b8cd5195e53e40c3814701af223c0f680db01ae20aaaacc7992ab255a63b68edb0cba4e9c73a83d3007a090c435889510da2124aa585110a523aecaab811925be55a2ab5c7110e95555e0b185292aad55a66fa85110cba0f4c9d38e75022e069c75c835d1d6a14642948ecd1d761c443a58769076e559614184671b65) (ReplayFast.packedGroup 6 0x4f669a593409f97373428e85331f9639760108015019137369a58f1e9b53005401080c696470104215953700f208ac20f84211cba4f6471d834b1cde146c381956d068603d41a28e41285637341388299268236a4432886b00b62374410891709e62c8c2c584711cd21a947284dcd9cba1c0c28d804108420f2c72e820303ea05ec2328dcd087a500c278542b8ed250aaab6d5371cba4f6471d834b1cde146c3208f571c6a010403c8273058255b29ecc07904ea01049a0886d117654dc72e851508794f5e71a8edb1b2a39442488e689c9b03d47265337a66e4d029a5c27300f13aee75d8e02a66f1c0c28f80f910ca21b443588dd1092245c278811f0af21caa7eac51f0e064cda75dc07904e6108ca9f8ee505820bac5538bff189a0c9434e8c5281af552c3208349069e035c7018f1b1e7a3d5c77282c91eae3b9479e807908463ad617584251899035e03c804101ae2494437891b84e64d0206bc3492a961c041ab953701ae38547138dfb0a36557206bc34f0692552c32083572a6e0c9c75d8eb51eae035c48d876f1dc1246e48d876f1e2d246e020947512353e0603c8423084a0bac3b6813b1949035e02080791df2035a7abc41f08463e0275ad53706ae3aec02080791d6a3be613a8f9a9d77149c28a8fd49d6b0d24aa58701064e035c39583492a6e0c9c06b851b1e55382643688bb1bcf14a421e4ddf85d63b926cac41f08461ac47c04d9385ca08fa655c303063232aa5a2cdf71db638223efc311064a2d12201d34b2a4d0f4607c811e86fb0e8455440d79e720d5c77c407981ae10842118d9527960a2c1488eb500f2377c75d837d008200d46d7437d8842108c9e582910516100c75483571cf60da4741837d0842108c33c826f00223ac21bec4251b5e364c20f84150842108cab98df315962afc567837d0d3a1a7c1e884ab093e4f5c56d88090dba1f7a201c6590842108c9e58271268219e4137801b0022100c16b82d5058238c46fb8ee3039e0332201c86b114621b445d88370842108c33c826f00b24f2c1388f5700fe21ac451886d1176108421193cb051e0a4410181f51bce0da40c084029eaf108421193cb0522057c0b38de706d2100e210842327960a441ab8db90cf209bc00e80111b8210946e0843d0a22050c0d08403079e38c46db4ebb9d6a108421193cb04e20a441458ebb1eae3a1c6e2803327b255d411d4ddf80f23ad421084230cf209bc02c93cb04e20a441458ddf1d0e3714723803302c201fc419886704764f661608e311dc9393607c8fca9bbf108421193cb052219e4137801d00b209c475d8ddf0cb201049ec8da91c9a4d04abac86d106e55a60b38fb2a7b3010432c934110da212441b852902ca047c07b80f91f9601fc6dc4fcb883e1084a9b83430e263f526efc42108464f2c148827105163aec7458daf1c5a00d40b08fb3106a4c846ec8529023d376607b80f91cf654dc74d40799d6a1084211867904de006c02c8011279609c4148828b1d76376403c86551bbe3a2c6d78e2d006a05842998fb31f4f4e2c21e4ddf9bbe059c0b28da89bbf1954020934110da22ec41b807f27b236a203cce871b8a391c32b803302c24d04436883700f203ac0648e029bb33ad421084230cf209bc9e5827105220a2c6ec8e870036004406486571b8a00cc9a0886d106e016470180eb02ce01e26ecc7210842108c33c826f003a006c02c8011279609c41478291051619546ec8fa70a2214b428d8e9f1bbe3f2c020953726825454436815f106e050c03e836f01d6073c70d4fa78caa3e9c01a843d2ad222f443780c9268255ce0758df29f4f195478f8dae9bb31084211867904de007400d805900224f2c138828f05220a2c6ec8fa72ae30744066556f808255b6a3a823eaad300d4ab44fa78caa3e9c6d78df3006a03acab4c43d271601f27d3c6551e3f01047cd4dd98caa1c84288851b2ad23c7c0e9956f00824d0443688371f4e55b46ec4fa786de54dc7d38e14aadf3a6cab6d53706dd3c7e10181f51e3d55a6288820303ea074478fc18102853ad621084230cf209bc00d8011279609c4147829105163aec73f8f1b1b7a19640209569047e21b441b8f1f018e108421193cb051e0a446de828b1cfe01041388ebb0cb255a411f886d106e22ec21e8f1f1d6a07442908f2eaad30b047188ee09d6b108421193cb051e0a446de828b1cfe010432c867904de01641388e3b1d6a21b49a0556787520ebc62c4f1f9e3e37ec02e8fa6aacb18e436a4e31883e108421182b91c620ada41dc88d107555865ff830d1809555e331874b0c821b32aa8c62f0c721b42aa5c41f084255260828342aa6b0c941888ca4aa671abc9ba54278a3a14cc2978e9b1d523a7c38893a78cc61efc3a54fdf8a5238b27dec533284d3ece02e807e9f4f03ac03e4fa18e22041c29f93ce9f3751d49a04f9580ba058403f4f8f917610f27c0c0a7057d3b6e20f84231c1f1ae405982be9b2b197c6ca4dd3802211026e6ce5d0aae3932120c8210481365606b8d951b9a374c7074ed58b0235ba768c44f0c4e13c2766c8c111853b2609d817a9d8b195c9a04e0f9c1e10fc21084230cf209bc758c01b0191374e06b8d951b9a3aec3f887fb040e07f46e994390a7a16ac7584e578af2160457d4b0995fe2a042bb8b089ba7035c6ca820303ea108421193cb08ce)))) (q (q (ReplayFast.packedGroup 6 0x2eac0e8813f0f9633ea5d5ce83079e39fc1b187f1083e1fa40fa8bab0a723a7c3e58619179a17346824bab80f2107c21182eb194524b620f87a31d3e074429c8bc507fe33ba440c3cf0e0a0cc4443888310fe239443d891d0e5a1e643d087a31d463a7c0e88881275e3a44352858b0b3213cc74d476d9d0639ec08a83750eda068401f80f70a520484420932110fe22e4a9f8e79079e0cc4449c62108791db62948e83083e54fc73c83cf0eda22043a38bc507f633ba440c41f11022f341fe8bc29103107c1fd840119ed1db620f8c63175a31843a3862387fe31a21d9c0d71d0e0aac73f8e7b0766107c1ad835d1c5a3aa407b803f0e0a1db449188490242068431184128edb195401f841f0e5a1e645d584128c473aa43828655007e1e6404dd4290e59017e115809b00be003a1d9c35b06ba38b42998ea8855737cc155892d0c46144473d807906f60e7420f84211d060db41b783b31d3610e408387110a1a22043b68e789103012c1ce807904961fc40fe8421046a3b6c05385ad0056074413c84250286305c042829a876701e41bd870b01fe0cbc440889304f210941d9492d97760da47ef46239fbe24b45dd86230a2a3a6a62bc6310c821d2a311c5110c461c44083850d1d4616642488e90925b1da4288892d284e38b2496ce7b125a2eee2938ea8925b365473c807906f6107c21083691d061db61e784251985188e2908e9e855739ec03c837b1be61fc40fe82ab0c42194432a8ea31d5224b43b68bbf1c5a2eec3118e9b0a8a03fc74f85ab065e1a944438e9111ca16342794bbf81ee00fc08f9399065d1db66ca8e7900f20dec20f842102be0ebc3b68cc3053e3162496cd951cf2107c5df83cf1d061f042098369034238b407b803f12592efe20f8421198e1d0466242ab9cf601e41bd8df3083e10841558e2d18ae057c5df8ccb198a0ebc6708daf06d21cf474183f319c536be73d807906f6012c1ce8ea906de1c1439581cf123a050c43f80f5065d2efe73d82ab1c5a01e41bd8daf1d522efc74d8dc11d292efe382807906f603fc5df4daf9b6e3a5262bce2d00f20dec62b80ff1d363a545dd8daf1b833aa41ce87e903ea10843fb85391d3e18643be876f0c1a33aa62bce2d00f20dec74a8c571d5236dc3114c5780f20dec62b4db78a8a126c74f4daf873a1fa421087f70c463aa43be876f19c132867c788868c47107c210862298af1c145dfc32f10fe2474aae4bbb883e108429f862399962d4c662836902663a0c1f88bbe855737cc73d803f01ee01e41bd827905560684090953f108239e4438887f05d6154612b8627065d0aae74a82ab093a3a8a155ce7b022a01e41bd839d083e10842118d951cf20bac64f836d06e61d1c20940d7aa6e035c31185511d0e37cc74d82ab1d520d5c1a583511c5a39fc7418e4d0a3a54fc73c8c5700f2107c21182eb084a32846528bbb07f21d1c6574c579c5a00fc5d5c1a128610aae06b95370aa2188c6f98e870556552c716841f08420d0c07a8e9b0a361c0c5d5872b007e315c45c843c98af00fc99088c11383270408f4bab807e146ca1442abaa6e3a6c28d87030c8218cc7ab8e7917563a8c62b8daf0e5a247446e84f30b164da4748809f0d5216341558e9f0daa1f141618e829b5f190431987990da9315e5d58ea32a6e00346ec8e2d06920d3c73f8e830c823d5c73c8e9b0a361c0c1618c571f021caa62bc91d00963d5c73c87f103fa0aac3548e9101521a94ab885aa855721e47ab8e7900f20bac1554bab893a3a522a8c55106a6188ca9b834d068e2eac62b8f1b1c763cac78b803f0a6650a47ea4c5797560d342a8835506a6188ca9b8c571c063cf4a9f8daf1dc9315e62b8ded1c8254fc6d78e3498af1fa435e87f10f92315c6e080f90a6600fc6db8dfe9b8354fc6e08ee30f42109416e8c769b8303e43818533007e01e421182c705d63704aa68c4c9b8310842118c489b6f3f54aa7892298af38547a3953f1b5e3bc25d5c347069a0d547138f531e7254fc6d78ef68aa30d5406b8e8b1d6a154471083471e660d347a7953f1b5e3bd22a8c6230aa22eac1a38dfa989721c412c4bab869a37fcaa98daf1bed1546aa99537286e0d4c1a683470aa238d47788ee1007e14cc07c8bab023e058414b8db6975703e4381853310822374279858b0d4a3bac2438eec8aa31c8403c841f0846370471d8f170a660b0c1758c4f189a312c2a883f307e2315c2f58baa9b8350dc6d78e411e8e00fc299870301f2390403c820303ea108421182eb052e05e46e081612a8e55345a14eb59eea554c772834d068e3cf478d8daf80f2108c6d7462381ae01e421186230caa193c7438f75069a0d1caa98f3d1e3636bc772462381ae54dc20f84211d761944745871306860d541ab80f51d36188c7164e8b80f2108c7548fe5069a0d1caa98f531e723bdc6d7c2c31d69188e28e803f0ca21884311807904560d2c1aa8df31d4639fc6ca8e792ac6210446e84f30b161a94748809f1042016c0308daf08ca3a2a75dce8706aa3dea06bd53700f2035c32c86570ca6380c7b48f7b1eea0d2c1a883571b2a3c6c79e8e471dca09d401e8e4d0592549c436884916471464ab140d7aa6e01e406b8ebb00822c8c70a8ded0a3a3f2c713834b1df237ea7e5cebb01ae2c8c6f695371c2a01049a5933696473f2c591542b8082) (ReplayFast.packedGroup 6 0x17b247ac0610ce2113244fc5811a85209e46088268e1314249ee801d0c764e522cac1a11b5d017e382884b0caa10ac47c80f70e5a1cac10681890e120cc419785c30b2a0fe40a388f511f6223444f885b29f2017ca434dfb8c06181c30285791da937e63f787e70c0618142f685ef1bef07543e44df38a762d4a6f6d3351171377e31795649757180c3028baa9bb31efc30186050a8a17b26e6c6652871371609985f09b8319042874db98c0a182405986b9090936de3e185f09b5f1e642f94d95897612e49d04ce381da12dc53c4ce18c0a182423f847d002618c42204ccb96f6331e2708b7c998b1f5c3074cc381b2037441047a9a8fa1ea2657c6070c0a2c22651c11f193f50943964c69a74a046a45bc58511d622da631c4dd15dd305e0e880ca9827180c303860918262bec26a8ae29827138c30186070c12136469f4c0fa8fa1eaa5ddcec101052ee61758258975b144428a8b5d1c312eae3df85ec96bb181c3028b4296a71c449ee4b4583ae17ba5a1c1070a1108ae38280f7087a22d445e88b910fe212c1154b0988724e324edc6050c122706357847c925b0ffc1fc8b5c924f195448e892310fe22ec003843c8e131c243c18330923710349e84915902e4d1a1dfc3bf0731244e07b8705023e4e6419848839cae2c2243dc84911ca2702439c06104b121a633c82a890c30b9449343b385c20eca3f8c8e5110d1c1e17082428d471e2c2d345518d621b5220ac6b10da110163e286d48767069c992824286ff1abc240432d8d72120a195c5ed032617da194c1930b5d0aae1558886857f3f540d3892310924caa155c84916b50aa61c3826c854b4ea499942a38e8a1f22150c76529e90a7e982886684af16649f142538082540a128c17b053205f2115c91701b70cc447c80d787f21cb204ac0d7012a0aac06d86592855036e32c80410a2251d206bc0950a220aac06b80791dfa380c72380db06f63c6c11580f700f20d747bd870504e6094a115cefd00f2391c06d837b1e3603dc01e8f3d04564f6430f86210ca63dd46ca8ee505920f3ca938331049a220c43d82a884573bf472380f7007a14444368849023e057c115816305323712115c42107961d041ba40db80f209cc01e80f700f2094412b40958556025406d822a84af0a7c43293410c421874197887304ad0a7e438887f0aa10946a9f8dde8457380ca9f8ee501ae3bf472380f7057e0a94128829f06520d747bd86570846276c20f8ca3007a01e4627825305460a841154329aa7e24547724253807a195c1299340853f54fc14f8ee4854b54fc7728e4700f2080c0fa8421084614ac15242bfaa7e3b947238079040607d421084230e0a0a967bd835d1e3605f41bd816505d62d0a128ce4700f2080c0fa84211e3605f41bd82a481b7025415580d700f2080c0fa842101b637e46f682511bf60dec0be8529054b05945a942518a5209441ae8e2684a3035c6fc80f70cb201041528078845708ac127825110bd090641688a881b7036c29080db0a52398caac85271cdd036ea9f80db1c6a54fc76f80f70cb2010403c82411dc20d7477b82a58e0a246c129c41f10da21ac424891702423464396424180f21084211837b193e332c1808c5a81b71964020807901b609041298db904ee3e6a129c079084609cc1758c1305320dca120c2c1053e01e420f842318c6313c19482a50481036e06d8079083e124415f829f06f60d7479987c1082607542478f2e84831964020842b045609341298240853f107c2108423198a327c14f8c5a857f107c78887c1082607542478f0c81b70afc32c80411e06394407b832b1f5a0b3406d432b8cb2010403c841f0f82104c1ae81a106563c8a15fc2bf05de3c4403c842108460bac64f835d06f63cca195c12104ea4c8a177c7c10fe1027607f809c85db19640208242857f0b34153c65904ab010406d409d8e1613ca04ac2ab012a3cf472080410cb238249ec40958556035c04e8e031bf237b4020865901ee0a9c121886510da21ac437887f1092228c1b68375012a0cc438082551c421de433193a70e96386c3cc81ab080d095643c82ed09222d1204ac0f7012a14a40904095879e2d146fb80f70856108421181ab07f20fc470d84911c421efc66a8caf065601e4115841f08460954129886110421a8c04a82be854f0b241718df72aa6388204ec2ab01ae0a9c04e41a586f60ed204ece47007a3bf41b68375013a06947ba865305c64f64432887905da3b947ab86310c8224b2176c079079e1a9c17582a8834b36543318ee505920f3c07b8079083e108c13982eb2a4e303c43283c510fe3abc3a5409d9c8e01e420f81f503fa108c3cc809d1eea36543df8ee51ede076c1e781ab05d62ee204ec03d1b3a194c17193d910ca21ac434887910fe228c489809d1dca3b6c7ad848b1ec1027607b8079082a0f3c35382a9055a0cc42028407065a1b1c17782ed013a1c1c3848811034a0dfc9d042a7808219649ec886d11760a9c6f38e36854f010432c93d910ca21fc43c83b30a520a9c164953f1c690a9e15393d6925b1de43a542a7879e245415482a70c5200360068330922b0bac03c47f18cc61db635786d4876719646e642ab81ae3a1c6f982ab076639ec3b68e2d0fe254fc73c4881922e24523f8ce7f06c63aa429386551d061fc420f87e9079e220407f8e9b125a)) (q (ReplayFast.packedGroup 6 0xc7c1848c4c9823558418c83031821566e0ae839a907f1a3c41f5405a80a183a8c4c577187d42a68c49093058242a28c4c2d7058a462243bc87710e5566653f831916dd565e0f785aa99db0ebc1d08cecab2b17a436955938bca184aa15c305285556460ab850cab1f1604a1a558d828e3d1aac5c3271e8d56262d685a7032e4f3a9aec81326ba22caac3cd2d16de160469355858bb616b2ac1c30528564f5e55c93d718e556062bb8d5eaaff17443d7557d8afa16046414bbb80662eea9b0d36111554bae97590d3218e124486553e782ba0e62628cc5106224f9aabdc57326a1312e6258864907f1a5c99a40f3907e03ca439c67110e555e60f89312aaef0884065557398b20c945545513aa265432ab8c21107fe24e2ab6c8f311554f760c494bf29a9314e40782130b9a1be20f1c919167906de640857b192d06d60da81e3036d0a8e3f687e505451be637c860e9813301c563cb210b02302a185cac70616302455c830918a54cd64a493dd18124cd455c55658aee35f2ab1c3db06e532ae18d831d15a5310e18d831d15b92efe299837b0e0a2efa182ccab06360c741828abe986730cc26a8c42aa9701bc1365013850a09e48095537aa6e552aa7cc0a529f1557605480c8aab32c3418c8d2c984b46fc850849323912526612894906360c7454c5553a39a0b7c84e4ac7958e0c6c18283171821344669384d51a21217e07b885ea37b46f48e491bf091e474aaa7c07304d50e2e037838aaa9b160453f554ba32a0b148505547819252260709488a02b0b1c80a553785be0b1c84754e5901a085ca724ae995d2135458354458fda1f94a224c15982a2e642bd8b86982b16042bf8d66958f305455082ff158d30561818315182932ae6558adb06022b1a612cc2512922a82a97d311041536ce0088db296732cec2ba8b38aa2716042bc8c84aa1b2cfc6498577191153e60df80c490ef21dc462935087170e2c1364c51965a160462854f58af24d42a72d4f92a52109a597c3a3165d534e411844ea9570f7415e549787520ec46005489814e0bd2a43c6bf18ed2ffe599832514e10c2e185830f06422ffa185cc0506163132a3ac579190d51c6558832518d951162f287c6a86b31d4a16c325157550aea158311061e2ab2a15cc4d064a2a9aa13c1d50195509663b8abd864a2af28e3c10b0a1d0efe12e83bea37b471c8de8495236d471e24884a7238d309618c831518494f769ee8aad06422a529f3ca710b022ada9eec323064a30129ecc19107cd24662c08c968df3241448c86f8a7af0c346294c03980a30341f98c02a787436424890d4a77b4ef48db8499212d4ef6255849121354ebe24990dea753029c06452cda5724b342499110a743010c0645399807e14cc9cac70527214e3638280f706614d2e9a582dd05b642829a5d09505be46ca9a3cc2908022e9a99bc0f71dbd4cd618f8c72a64b2a0c55583f915790a9601c82a49a771fb469d43b380720eca15fc64f057d4c8e2db93c2a60b149c7b04f03a01a3c0a772c5b91dc9364e01c8d92a5f700f49a04915883e2452430c22910c107b620e81eca5df0b449de4fe581be525a7efc18b28e13f2e2de943496a714445a943bf82a20efa7d6c3f92a193e6e11194aa9f2b084ca444f8f844a4dda4a3c795128d3e0640c86169167204c4594987808e261a7bdc53f2a5d3dd630292fa9edf0b5416091f2935f0c1c4d74f69809e51027b0c65508793d6e2cc84829eaf038c2664f538eca534a7a7c6730cea1ff20d2c27503493ce62f08f389e8f1d441c04f3d814e028c17c4f3989ee3cce0c985aa9e5f088c30a4f2b84425392791c7f30fda1c7c5a74f1b83f207c40ec4f1780da082a788c3bd078a09a24c3c2972711053e9ed826d029e50b24c2c985130e192a536c2110436085c5364f0d8bf617fc6bc4f03a5de2e6c97785731af13bf635c80b30bc6120a77cc6eb0c953bde3f693029deb1c4c3a54ef1814e0af2776c0e128d138ae3f287ed0f8d06160c281fb28892d4e28c852b0a523dfc5a98f6c9c3337c428c852b1c3239447154ee583123b92775c21303613b9610981b29dc70c6c1928ab69dc30e8c1d08b9a9dbf1c141974e799cf201ea76ec9db1fba12947e04edb91ba13c276ac5572a8130de07c80f71e1530d661a8575186d3b4e000843c9bf352cc6fc4ebb89ae30c275bc1d70be13ad60188f948e13181c30287089b5f181c3048dae8b23181c30485909d5f19a496f4ea9839e51a257ac6030c122bd46b44ea38822032a74fc047019d2c8e07c8b229d37147c3954e95aa764d02748c03d023d3a2e0e885ee9d0f181c3048ecf282a3e326dac6070c12372ca0a8db49d07181c3048f21282a3ada73fc871106139ee32086330da939e641c88c69cdf016ca894e639cc22c2471c4e57827e032a728c53716a539362a18ce09c8f19b49f34e4181fe0cc271dc4b711e938de25b855716ed36de0e986030c0a15146db4e358d620af2716c37b1d7d2d7629c8b5c9b5f39dca0a8e8e968b180c30285411b5e2d1246dc8db097d164675f94151eb1163e2c8858f2741389e30386091dba50547cc4e2180a6508270dced3282a3e4a70ac7c10aa1382630286092701380e30186050f7e17ca6ffcdff0c06181c6b085771ad137fe3018607176f16045db4b45993a180c0fb81ff0c0a238c5a24daf8f86) (q (ReplayFast.packedGroup 6 0x1b9460a95c1194a0c646564ca58af63292674c22102660f0c9f281db011602140c6818f005608c411b836c995b15ec5604c15958a0c64acf46e58dd206dc180959f036e0c0c18086e5107e1b8c4ac895b0c961fcc2bd8ad32b5230462ba8ad4961f15d45c14b0583f20e5a56dc4390866152256bcb370a9d2b46010814295933dbc8d782c323212afe0fd83ea860f0c1c0db8a8fab620c12486c5db0c251b063608ac9063232b2360c30306022b72163d113058e447a183c1b70dd20c1cacc8307036e0c6c18e8a76860f1ba418381b72ab21b04aa6890d115925b600d80e528ed24360db86e92b8a25b441f890d036e1ba454783190afe2bca547c6e90afe345a456cd2706322c1a360c6c1107e1ba477c8307036e1f94aac88ad06322c3c10b9453115e215c1fe857f15e64d540658a8f0bae03040d986c50312443c2ec8b04915b06dc37483072ab220fcae2896d27821b044568adb042a34bc40087e526aa2f4c2eb80c10d8a519467985790676563c69048ad8dd20c1c68b81b70afe5562360c3072a9a1ba40db883f1b12298452f8d8b1a4e20049e083fd075e085c21388ad111a30542bc8d772b4633a43a881472a6e0e02183c307036e0c7418d954d0dd220fc4b695c515b21b04486c73128691b060db86c118851e6e37487308d8306dc18d831d157d0c2641f8730860f0c1c0db831d063655343f28ad926aa1fb40db831b063a0c1c56f883f0dd257144b693c106120fdc9ec8ace861306dc18d831d15a62b7c36086f315a2180441f86e92b8a25b49e08c4310124cd43f686d90fe6304449b95bb27b22b2c1848ace860f20fc3748ef9036e0c7418d954d0de61fcc621933512da57145688ad915be2a1c40493c10c021b04200830719561ce4add8acb0752051c486879b08260cecac7857915a91e6e948879b251d24362ec945115ad1e6e3a8841b0fda1b643f985c30f362b5c48684fd111a562c38f430790120c1a9e2c2d905ae422a183c723060d4bc697893c4991f53dc647512985b20b0489453d988160cec9ec54718bc251c2610c5751841553637481b72b965564ae586e9036e553430586e90632561aae5c1b7188606dc18e831b0b0229daae4c97d075227a2ae3d3c1036e1ba44b655c5ab8a25ac18c8a14ab8b0c6c18e895892db571450b831912d9571618d831d12b5536611a8233046e5362ae1d0250502461aae0c091285556fe3df86d4ab67049c0bc46ed877656ca0dbc6ed036e56c634e82fea7af07c430d46ed8dda06dc9eb55ab8af231ba44ec6011fbe1e1444e4c4f98da313c1868ab0aafb07c42b45573872e0e540ac826a98ab315463a5537864e563aa94c5d52a6d27464e88b3f2afa324a4e8d5ab13a231faa15c3c32b7d509639e877c9f97114c2b24ef98d561b3a4e7c233046e0e52488c5ff1f961e0444ec8f3122119ce33986a08ff73eb41fc818711391cc635586d08ddb06dc1dfc6f52855090622995a684371bbc77c41b78de61ba43768c7b0c0220fc4e689cf278256c43f287f3157203540db87fb167a0efc6398c5d082e086cad48c8702961cc464b83a30aea324411286190c2e4d542ec8c99176a32341ff893903120902398c7e50fe61cc23fdc6e90ff6246634f8c968ff71ba43fd8c91139a273c9e094750fca1fcc27c95790ad11fee34f86e9123106de37486ed190206dc37686e92b6250943f9883f139a273c3fd54258dd21bb43f29425287e2cf2a91c33b07cd509637486ed0afe325a9d7cbb507fe32620dbc6ed2b621a7c37481b719213b8e94093af24e125468bc851522c11feea9193c08de31fec3fc810302851bb6ad88ee3284a1bb4378883f0fe62544a91c3c50e66543aa38c4fd1e654df697e937ca88b102c1f35435aa465112a12cee32b6250d4a128bff01220f0c7c7817f027651c42b895b8a84b50d4404883f0de21bb44a88ee32b621ba43f287f30afe15e4a3893550da256ec39c95732ab651140a394252b822ab45598a83042e563c1ff8327084e54a47a355c18d7e0c9410a8c6f175e563c05e85d70676519463055bd8322246aaddc3b904ba56f2ac7c7ed0fe613e439c871e8e630f24398877c9dc7563c7718c70a94b5294213558fab621a7cac795baab7f04ec0bf55bd866e0e52addd4350aea56e663783251565563eac786ed0de220fc3f9943517fe25442bd95a928e125464a88325137e270c325558fab1e1a7cad85567887210d42b2555baace556aa23c15d07364c9c59bc23708721c7432549d383e2511a4e8d5ab2afa2cda4e5c9d113a6192a4e4c9c91396192aadbc3bb28d556d61e3877cab670cdca3555b18dd24cd219fc33f07cd56be3f287f30e660ef43be55ad864e1c7aad5c57f0af62ceaad4c4f9276925464a8894f0c95569e27c8564ab4b192cad1c4f9264d2a5ead183192b422a5aad1d5a12b3d315655d830d18a95686112861aab3f2a5c1818ca8ab2315acac88564ab3b02ac15d557f8b5e07e42b655618f020624a9bc7ab28c7518c0d8536190020ff410b936128a70ff41d78938a5e70b048164c1190021c8cabf4abf8afe2b4a183c0c10802045c1834aa7a5e654da54bcad906022b1254ac11703691ebe2f1945286131d44a9543078d8a175c0da94630f5d0bfe1848a95060e0c4c17f8abe860f2ab41838aa6952b0c2454a8a9706022a62184cc11062a) (ReplayFast.packedGroup 6 0xdc15f553783a254da58ec78d1639348610a8d20ab0b1e2cac2558d87525632aa7c75d2b4d185e1128616a60b00d49824d938ca6364a6fccc9d1bf11bb63af86eca8e31e3ca3853d98f224f623d7c78b0f5d4f9e3b293e6aa271a0caa75479a99e51e298ac1f52629163e2fe858e91b7180446d487b81f221eaa86c4a50916432a59cd50d2a262ce2ae5c74713a14dae9b592a3a5461274252848b21c95716ae295c9ab92127425290c6ab9343342559240ab8b496c923849f21a556ee245923ea823149c15351e98952126c8664d69808e4f325c4cb891ad12f266888bc8833f16740cf4d11a3d2344296ec6b308f94a8e96e848d093e4a8a96ed0ed090e43fa8f4c2e705a20b8c8474d119a22425416690aa9a230b948f44c3382de082a594cc45187a15e45944a319a2228c4619517b8af235426b3d2dd282214a428a917a970f2e1c6b35581a7c6178c5a446f1808a1bc2a9dc23d0e5f54ec39754298fda1fcc2b6937183f216aa8f9c48f21f10b2e16591f2a313147c8744ebb8caa00fc29994290e5d28c61908a3109aa2982619cc3309c23aea5c3d189170e15bc5c751898afa5602806d00d1a51302e5ee83f119f12cae29a8e46964f302c5958575164d302e2c091888df3203c37c4c01980a302c1d18c009643301459083af181547a616982e7231541a68f4937120d156ce1a583632762246aad8c5190a4a4b62ad4cbb718e5567e8d584932359563e3328730ab170eb41d38c58ab0f03e428e8c189f2b0ddc7ca836eaaff0ddc1c38374aacb0074136555ba0c6121c24e9064a3cf121c8f3467d8cfa09aa9cac0412729556601a9390a06f1c0c9c8500b8e061c1481b5007aab2401c805851b20215566aac85330a3a41baaacd05d0a3e415aaa9c7050e5955360058c18aa6f012c29c8b48aa6b1c0c39654ff86c605ea151c7ed0fca1f241518737169d53dea7f953529ee406aa9ac27d0506461aa7fd1d9234a09dc82054f784ea4092a42c3a316a14b6e96d92b90a2e4ac296dc5150a4e4b6a654c03f0a664e4238ec71d195151deaa982d9220e0b5caa954638fda1f943e482a328c55196aad8b32a8c71cdc10d54538462091401554518e8e17ba664c3a919912cbeaad8b2f167d3b86869848d24a92c7620683e896232c4458e4bc9a1be47dc16591b2976f2edc5da83ef17912c461d78b1099d73b8467583af16ad2ff665c8bfca897196c368489d93de28b44d489fd14ae1d442e0889ca86b091c368500d9a3e15e45b64cb999720ebcae44f95820a050a632ca190b0225ea5c4cd610aee2e225dbc3fb07e2319a5c2c3fb07e23192587cbb7201a2c3c5c24d05886a10cc2344bc79a0a0fcc1ff8bc69a0b34141f88bfa9b1704442a74bc1a8c61eb258ecbc107422c72485cf9512165212683d4db0be533ae7708cea995b065c6c54bfd995a265a5e5cbfd07e60ffc5e54bfd97fa0fc468353b989fa17da9bcc49324a14a8610e9378928b4ee49508945095a12a49515379817a17349bc53d5a19a03ac820535588da43e29a7c0bd09b2436a9a6c1ef2625096e030825aa64704fc0ef52e18baa512a542ca85150e0fe45674ec18bca1f2a75cc73706e927864b38a11061a2782542c3f307fe2a12693c4d91a9d32cea9a8cb31a2d348610b820d150d32ce1868cb295832b4c579830f158103ce079860e99834bf40c04cbd8392089a65bc4531ea532a6088850c994f176c3e34b05a9462f42566c333160a0f9a562cb4b0fbe16045624acb959a3ae41d783a915952b3656e8a8107422b32583c5e729052b560f7861895872c1c56a8ac2958b329c5624b07960e0c441868d20994f32f41928ca8960f329c1928cb6958b2b145834ad595aa0c3c57e4cbd9a4e0c3465e4b4b96963b04696830d19813b0697093d496974c8c5864a739d8201fa3efcb4b0fbe29dc1878a7299530c446544b4b96de29fc1868b4a958b2b141878ad8a6474b8456e42418fe6090410d488382be220a979c0170046031a695c69d168d33c63f687f32afd2c4658a83a3162132e6ae483a312ed32b650d83a113e9329633186cc902320442134bd1901a109a5a6cbd119e20fe46954b49820e050a5a3cb47169a32945a48575171d2d365a38cad2aca2d325a3ccb9194a2d242ba8b69061e2d1a652c5810af2329265cccad169a15dc65c51138cf6117a7c7c49322c13dbe35f93229b1716bc2d684ff0bed33b6019934e96b32d641d18b6e99a333b46684b7180664d3411d4b4d973e2dc41878b4c96932e645b6830f16913626ab394fe95af1c4c56b4d2f825205ea5ddc653177532e665c830f1a4532966528cb49a23344427084d71a1d14063f687f30c8e1c7c280802a997f1acc2404cad9b1234a41878cbe994b35dc1878d1e982b0294051820a8dcb138c26a8a9a860f0c1c0db86e50dd22522372c30705fd1b06979901c860f0c1c0db86c10dca305418c831b161a02441e1942b1f1e2bcc2b88afc982b0c1c37281b70786305418e8c43012250ac7c78cab0ae22b5260ac30707861b943608d2d012250ac7c78d170ae23482372c1b70d820c1c372831906362c344568091285615ec57946e5860e06dc372831d18862b64048942b0af632aa372c3070d8234b469380910dc92a5e97e95b300551b962bd942b1a2d1b0618381b70d821ba43058a968d8306dc18386e90d82))))) (q (q (q (ReplayFast.packedGroup 6 0x564a27cc601025a1934120826f160a114c2fe8d0d1d7a2b940f984f91452157c21c84e51a92207c5a7830d262a508c6584ebd8c02114c2fe8d0d0c36360a582c6010bfa3104582861b26261f8c3f2856b040213446868d8395ca0c946a44b05a9d218042fe81e903ca07c40f982250ad6020c3f187f30c26564c26885b11a9a34346a58b7917b62b941ff83af160a5492620c6010bfa31040f881f3044a15ac04187f309a2339e69a8d4b0afe2de2620c12326261f8c3f288190ad657ac126426f8c7609bc98987e31882141c22c9590988309bc98987e50246186c31c86010bfa3e043668c4127e21164a07820102ba134466c868d1a1a35345bc8d4907420f2c35f8f34988318ec31c86010bfa17fc69e850f08aa008424184ca84df18042fe85ff03e207cc9f88d3d08aa1bbc268424d8c0217f47d18d34848317ec2fe8a550c02351c2ff8d6f087219347eb8f5329c6339c65d93f51aca13ec12084cb09a2080405680e72bfe2c0c241802b04de1394357843f1b061a74620824d1d7a127476b53f58bf617f409693f51b06139458153f58a223f5c30085fd0bf6351c2ff8d6f0dce4e7c26595ef040202b42418d8526f61ad435787230fc6361c9fa87c9082217bab1ad6351ed614cc72f56358a3658d2b1fc4cb099a1fccb1ec2010ad958ee26584cd0fda07ec2d756398bfe17ec6bb96378bfe17ec2728afaac6b147c72454b9899613343f694b8a987169c2d487ed298551b60ce946cac6717ec3008bdd0a222dec67881171eba3924246814300963812b18c5af03f61332b13c6010bfe589a56ac81915a93ea67ae849b1f51587624384891ee1561657784e51abd3e8e30085fd2c392b562ed8ad52b09382e2458f7699e3126c28d849f090e14cc7d48e0b1ca654dc7d1479399e2132a3c7c78f0f26192ab17c6e7260558b635f8fdaac572becb14c4e51aed589e6998d430e463512752c6551d495896580872315fd588e3f984c30ad9009e00b802702852b460098ad0ac4319d43ae864aac3b352c3918d4c9c3b12842528441009e3872b0dc52b0a2e50e472f540381ce00aa9f1c6010bfe17ec6a195e11a7d36ae2958daa9fcf14ac7324fe18d5e192a354c4a31c45027e30085fd013e1aa42174fd78c0217f42ff85fb1ade114c6a34fb58bd2032a738c8190c25193632f864c9bd31774797464d8c6204b43268fb50cb63ddc252848b1c0a3d741e98f6b1bd2237448e863107a63dac73880ca9f6b193432d8f7709423dc27cbc1d128d11936326812c9efb14e49f142578a72095a752c51b1f2d1936293864d093e126c24e84871d4a3df47cbc43d28063aaa7bec6310cb63f6c7118faf07a63f42755c5fd0bfe1c0c2764ea58082196c3308ea49ce307440ea8e491faa3cfa6f4c7030bfa17fc6f44e29815200aa6f4c51709d904b60968e710bfa17fc6f48f7d007e127c24d849d090e38a47f08fe71f6a1abc05483d31fae03e428e84ef118222e421e86591d5601340644de9825a39c432f84671bd23e5c714961b2c393e5e2338de90cbe18042ff85fb009e1104230851102c63e5cb0fc58500ba23a4411844aac3b3f5cb0ac5ff0bf6058c28c85852c2a2374474561b894a12342518fe71f6a3f8435785351eb6004c2205619814602a4981561791da1612b0ac5fd0bfe03e427756138cbe1102b08c1070055583e40f8612a5ef0174225412da5ee04b47da560d827e033297bd60d1efa122c244960e825b584c714960d1efa014c21985ff0bf602a497b96151fc212847f38e2106fe114c22b80cd025a53a4b085615ac2638a4b068f7d00a620aab09d60d1efa1294251960f9fce37347f052f7ac1a3df402984330bfe17ec054960f03a206e47f084a11fce199471086a50d5e0dfc096853d1eea16aca7486cd0fd64bdc2b29611949200aab07d60d1efa014c066560d893e126c2438e291fc228247da560b8e160cba2cec59d0a1a14243ae949cac1300bc03e4cd3903a334ab03c80f0c1d4d7610f935cac0b10843ad87fc87071d343f9838304960bea196c0b30659580e1128614ac0310443e752e3a5c609baaffc7610ad557f621c84fb2831535e1ef94d6abe71ba498e95f305ed54f632b953caa5f54bc98e55fba2fa4584247916eabf3006c070826d263957de38c87150ff957d607082f8abe7038415e55f18e1e1c343fe47f18e0a03fc76f87f109e134be5258a4900ea01dc6978b8c90ab04ac09e9418909b206c9a447d59af60fcc67e4757828e06c442a8853109a22344558169084e09ec3ea83828eab1d5c3aa864aabdf1d64af6c45326f657ae10084d0abd31a243498248abcf114ca7140238046120aaf2c53b0881020e3ac856a8103020c0008080abc7195447c8705193d578640e8612958332cc56044858d5e1212aefc67f0ff904c640e8618824b04c409284232832082c0c7947aabbb1c6c015941900ce0beaaecc23305f932ae0a8817895a72b4c655832506323202569d5d915a5576e5868319192d5766579831b156132ae6368cab1a2d34b663a8c431a59575e2b58882abab17ac3e755d38d0a1a3c12455d18fda1f8437f55cf8d0e1a4412455cd844a048e40e9312823b048c002811c985303e407b9218983707e410080b4974b0fcc5d24bc7974e30a41fc8c1a969b2f1c5a655a78a660a9a6f3c0311bcd3f563278fd4857f) (ReplayFast.packedGroup 6 0x90432685f90bfe17ec21c850108d20cf45248d5d09fe13f410d84cb09a211e42d2859903e6081ca5885528a0310e40cb847b048219342ff85fb08a6115c22a8a491aba13f410d864b08ee133c9818cb503e608040718f81062235dc232869d187a34bc6e784871b8d065e23d82410c9a17fc2fd84330e3e065c280845308ae29246ae84ff09fa10fc015821b08f2038c9814501886617fc2fd833d1492357427f84fd087e14d410d94b909a211e4a01433d8a0613dc51e8cd8832f17fc2fd847b04821c7c096846708c230bc6ae843f0c02065c46f8eab1bb63e2c02e844b118623b42c281631cbe150ca618fcd08f2128cb068e16832f17fc2fd847b0c9a090438f8461185e357447585830b0a1da40cb86ef0cea1a142688d7704021394aeb41978bfe17ec524846108661e3cb188769087e17fc2fd8a4908c210cc23b84790c96065c073830709a1065e2ff85fb149210cc015819726ce150c19e85012bd6044a38fc71f025a1934120847b1a3a10cc23084cb099a1fcc7c0820126f611ec37385ff0bf658a27c0c5ff0bf6259c57d84530a06336238fc12d0c9a090423d8d1d0e3e50e4a614d1d8a22110402985231fce166438fc52b0a2e397a23dc6010bf6193412085ff1a7e28ac516871f1a3a34dc096852b0a4611ec7f38e5380a6110223dc6010bf628b4515864d0bfe34fc120871f08f6347496f94391bde1234729447b8e3e18042fd8a2d145617fc69f82410c9a11ec69b8d1d887e11846734b85832e00aa23dc64d0e3e144430085fb145a28ac2ff8d3f048204b45c285051ba611ea282c5ff0bf6180469f940f0d1214125c2c71f08c218042fd85ff1a7e159c2b281530eb2141677b8b7a88f7141428185990c9611ec01580530a463f9a38fcd1d0bfe17ec3008d3f0482193409684690cee116c38f8d37170a3dae29385230a2e3dc42cc8f6a970b18042fd812d0c9a090468e84690cee17fc69f845b0e3e34dc5c28d530e463b5e6a88da58d321a7c6a78fa3186134d61e3817e970b04b45c286010bf619341208d1d08d219dc2ff8d3f08b61c7c69b85231fce28b45158d350a06192c2af85610a0a17e46d28ed702f52e1630085fb145a34742348677145619342ff8d3f048234d4281864b0abe1584096845b0e3e1e3c2fc8f810026066c2d68fcb1aa656043d78bdd1a1e3f5c98a83c306920d6c9fd891b170a366a98ac6010bf217ec0c08ed783ea2b9c4a18ed69faf2054ada4fcb8c0217ec69b87231aa21a6434f8d4f186218042fd8fa38642343a7c0c6010bf628b468e84690cee28ac32685ff1a7e090469a8505025a116c38f8d37005604dc09e96329a9330c434f8d509a6b18042fd812d0c9a090468e84690cee17fc69f845b0e3e34dc5158a2d0f1e58d42d385af03f2066c0cb856900561d646a887231aa604dc6d2471f8bf618045158a2d0f1e17fc69f84f70a92153c79c85df0e3e16bc656819b028200aa38fc6010bf6177c6a985b10e3e050430085fb145a28aca77471f8bf618045158a2d0f1e17fc69f8f3917ba045427b81e508f6192cb10871f064e0cec3fd8cf89a3b18042fd8a2d145617fc69f82410c9a34d468e84f70a9e01142328ce69a3b04b432682411a6a18042fd8a2d145617fc69f85f91a6e119468e8d490ace1594b1a81f903e2080c0ab96210b5e11eca584d498bfe17ec3008d3f0482141469b812d0c9a34d46a4808d008a2b9c2918fe70b3236946a987231aa21a6476bc4e51a9d3526096864d048218042fd8d371a3a17fc69f8503145a28ac6a481f902a61b5c5bd8ed70b5a11ec32586891def15fc6a84d1d8c0217ec5168a2b0f161e3c6a986891a393b5e2ff85fb0c0234fc69b8d4902a6056c096864d048234d428285991b4a354c3918d510d3e024a6d2c241025a178cb194d49825a19341208d350bfe17ec3008d3f0a0a28b4515856b01064fc43f187eb0fe658846a887231aa635242cc85e32c66024435086c925464c5c35d4d498c0217ec120812d0c9a34d46a887231aa617fc69f85030a0a28b451587cb0f8e1044357941f27560244b194d358c0217ec5168a2b0bfe34fc231804919ce110268ec7231aa1339e27b954f29e2159c3f5876103f21b5c325847b0b5d336610d84cb09a211dc10095ff0c9532c60fc82011dee16ba620d5190ad130ee0b18da4849b07ec26285ae848318042fe85ff0bf609041268d6f1a8e3f5c617c5670aca08043f984d0849b093413744f982461d64abe424d89f2090409687dd0c0217f40f287d9185e15a49da856503e2185409193130b62207c12685e7187634345ed8b791a9635346a483af07fe1afca3f8426987730bc1208fca849b114c1264c2f84821f8c98981f10ace089430985b128aa1d6427c84530c0217f40f481e50fb234345ed8ae516f2352c6a683af07fe2c16a9294a3084d008e011864a89f309040968ebd10324c4c0f8822504de31042b4875908a613e2514d41f0dfd13e630085fd19cd0906120826f8bfe17f468e8af9063e0c9461d869d1ae10906120812d0c0217f40f481e5160a114c2af8d0d09f234d4137824d1a9a048c40e95cd2a1e088c3098b79073a1a7c5ed85b1022e30bc1de83ff0eae3362137c5fd0c0204b4326824104de2c142298a291a1a157c21c85f9103209249898ae503ea1ff42728d490dd20c346584ebd9032)) (q (ReplayFast.packedGroup 6 0x35ec39087dd03d207943ec83ed0f5624f442b81b30bfe17ec0778afa84c72c042fd81970bfe098c5c68f0d025a1cf40998d1f160a1ccc2058c8529920c0465a4733844217f42fd85ff1ade064c0ed81d71c8632742948f3e87af3f4428e8f7684c7065c5808f0d025a17fc2fd8a49149617f46b787210fba17e40f481e50fb21cfc39e87331af6086c68f8b0517c2078467e8be7126e24fc44d88b107ae24e4193839d07560e8461e8ce52c0a0e54131878e97cf17443d54be18eb633941d085d1181e109a582c5ff0bf635ec1fe8c84960710046424b01832e04b439087dd0bfa07a40f287d90bfe50fc309945515fa09bc2d8943f032e04b439087dd03d21f642ff85db16022c0c58c8b6914f60ffca5e95249607065c09687dd03d207943ec85ff16062a34272869917dd2c062ff8b0109ca1a646bf4b038e4225841ff840118dd2bf66b98b911a462fc42ed8d8109930ffc4b041978992065c07485fd0bf62bf45818cbb061a349257ed4a1032d13260cb81f3262613224f0c49f1c4513260cb84c90b462bf457784cb0b321d8410385f9025a57c407485fb13c22bfe21b812d15da336257ec4c9032e168c6178aef8fd6157c12645a3840e08042fc87fd08a615b42d184ca8993065c10087f3099215aa576c5010cd21eb63d68f71093a3f6a519cd9d093a368a4b0c5d5297a4b823d6c49b09423dda3aec12d0bf21d5eaf885038cba1d2a22ec6ef08ba13420cbc12d032e13f428187110c9b114c61745038fe6144422995908a0310dc3318fe0832f065c27ec45309a109067bb85150a423f442cc8fda832f04b432e812d04821c443f995670dd61bbc0cb864a898704b43318669067b2bbc7d784871eed09063f98c2f0ad2130c65841978dce1fcc28880170882065c30994552626176c97981f11df215ac261936a832f1b9c2fd8a5f09ca259a096c12d0c9a09040cb833d0eae4c4c0f984fd0a061404a26450389fa065c3ab931303ea07cc0f882410c26176419e864d0bf21eb44b1896108f61d743f9821b0a0615a23aec78f0ffa4c0c3ae84770c951eb627e81970eae4c4c0f982410c2617642ed85b128aa0cf42728aed15fa1eb45198d6c95fb28cc68b4aed97ce28ce229939e8f5b1f740f487d907fe549442b893d0f5a1af498f95e7196513f60cb82410eae184c2ec860109fa342457084e51a720c7c34e8c2a89fb065c3ab9313044a07c412086130bb616c4a2a833d025a180427e8f5301062bb45198d590afe2e02519c60103d207943ec87231a262f845bf8cdd07fe0e8458244fd95fa04b43268241032e1d5c3098aff262607d40f881ef0bb60cf430085f9086a13f49f88a330f1e16bc281855f1a3928ce5198723146d13f60cb8757262607d41208613067a17e43ac84f90b36118499684fc9a3b2d3c3fe4afd832e1d5c98981f503e2090430985db067a193409686010bf22bf43ac808309f2166c3fe8ef908c213f6096864d0482065c3ab861315fe4c4c11284fc95ff1664b0d8f6a8eaf09040cb833d0fc6218c3ab881f0c022bfc69c8cf189ca2b8257fc601025a065c40e88190eae207c57ecafd1aae1c8c6aa4afd89ca2bb2577c48b093a3d72576caed0e462baa431c5d929b607c430a4757867a1c7e3f287e32bd911ee31d863f08ba336219ec1970bfe0cf423d881d103e35f42728afe88f7065c120812d0c0217fc30985db0bb211ecb138ae309ca1a646a0447b832e090430985d9067a17fc23d8d6115de139434c8d5e88f7065c98981f30482193409685ff08f63dac26793030dce2b0a27eccf11c163d7223dcd1d08c2133219ec1970482193409686010bfe11ec27e8723067a184c98985db03e635142809302867b04b427e81970bfe207c40c833c8a0334747b544fd832e090430085ff09fa34cc2ec8613103e35042728ae289fb11ec0cb82410c9a13f42ec8ebd15b6184c7978615298e207c0f781f308ee218c9b384d10bfe14042728a4d28b514062ff8b0115fa2a3435f85d71fb513f612081970bfe13f440f958489fb17fc68a81e903ca1f643099455262616c42ed8aef17c608946b180bd17060ffc1d794a488f71da40cb8241025a17fc3f286130bb61764b1386e72b0a0cf63b487232c4a13946bf41978482193409685ff0bf611ec0cb833d1ed613f421c850108a61c7c98186e71aee13947c0471f8e3e11ec07185ff0bf614042298a4909fa10e422b81070056014426485f9040e0cf428893d30e2a0454326824108aa1e3c09681971ed607ec2d685b10a16133c0f481e5027a04dc5f68b8d1a5e3c3434f9393187a55cc1b78d1f075633941f687569a5f15fc19e471f8c9a090423d84fd08723e0419e8501025a11940788daa8a0311ec0968241032e0cf47b584cb099a1fcc373820126f658e227ec12d0482065c19e8f6b08f658ec0968241032e0cf47b5847b0c9a17fc2fd843508a61154524878f049a4c0c373962a867b065c23d82410c9a17fc2fd833d09fa10d4229845708aa29246ae878f0a92153c12685b10bbe178408a8d7b17da140423c814129dd14062ff85fb14920794a36930319fa1fcc10d95ad0ff513f619e847b048217fc2fd8c2f1aba13f423c8f5689fb11ec0cb84690bf617fc617854f29c632d427e939f2c5513f602285ff0bf6292452580e715f604a418880930d3a35da19ec19708f6) (q (ReplayFast.packedGroup 6 0x192cb1b8d770fc204b42638a8d03263ccc09f853b03b60bbc3d644c7898604b4077824d04de531c23b84c72a2214ec36a87ac849b130c2ff84790bf62924525826f032e03bc3f287e1025a14dc12684770c9611e42ff85fb0d0a58aa261c12d0e9211e42ff85fb01de04b4331866904de1eb43dd8d7b0986357412086c51909131e2fd8479169a17fc5f689391af511ee37b87a917a111e613780ef1032207c3f0812d08f21764a63861508ee07bc65285ab0a761eb223cc0ef103220740cb8503025911761ff832e84df09bc38f80ee83fb07f41d783a316a907f65b583a91999065e0fe819704dd0cbe3d5947d17a107f6096871101de1f843f185ff0bf607f42d58f3303f20cbc22e85691aba2fb42e98fcd0a32145473288e31ee1117607787e1025a1c440fe83d78b5607bc30a432f8e7204b20fec12d0e7203bc09687bb0fc21f740f287d90bfe17ec0cb81fd0bee0cbc6bd8d5d0e42206c6bc8d1f27b21f545f3893f11622f441d783a3171a1bb4672424d89960934981432f8bfe17ec6bb8d7b1aba1c44319864106561b3435f82070b5d07f60cb80ef0bfe207c0fe94e3158507f6077812d0f76207c40e8611032e1c4432486470c761fa43f287e10bf2093498185a108f2082c0fe92fd026e02340bf83c326dd07f632086330d9a177409687210fba17f40f481e50fb217fc0fe8afd0c8218cc366812d0e221c84230857f0bfe2e4c1eb8b18840f09047e888e30a3239aa0fec5ff1ac635846af8d1517c62e0c35f83ff075e3d441ae8f34832f03bc09687110fca1f8c229963d09a103be096850b01de1c440cb84532c7d03be096865d01dd065e19781fd032e142a077c50b065e117427a80ef0bf217ec1038a3d09ee193222ec439086e10d43c94207843611ec66c878f0c9611dc981820715de1ff2197c1fd0a1613d4077812d0bfa17ec1978d6483fb142c229850b025a07f43888c2e83fb17f427a85fb03fa295c52a850b01de359439f821b09a2080422e812d185e57fc29d85010f59117627a85fb0bfa07f452a8a570a1604b4261845d2c7e132c388821a88bb114c28541fd8a1607f422994b883fb142c27a80ef025a17e42fd81fd03f6081c26384c52be2168c3f587610b5613dc51e8afe83fb142c0fe87ed09f907f6285845d086e13d4077812d0bf217ec0fe845309a250a427b85a5147a2bb449e41fd8e2216ac0fc81fd2c4657c2285c4f501de04b42fe85ff0bf635bc5258a491aba142c3ab8d7b0e6a1e2c3a1821b298a11dc3258a330bf617fc27a8a4b149203bc6ae812d0eae35ec3a187350bfa35bc285878b0436531423b864b0bf2081c7a7475789ea17fc2fd962b0a1603bc27a85fb0bfe35745248a4b0bfa35bc096865d0eae2fb4a3881930d0a24f2546c6e703e628ce22a84d0927b1e3c32584770b591d5e28584f50bf617fc5818757127334642eb8f4a8eaf17ec2ff812d09ea17f46b780ef1aba1e6439c865d0a1629245259511289e14ec23b864b1bbe1eb2285c0ef09ea17ec2ff8d5d0bfa35bc2ef85e11af62fb4581812d09ea03bc2fd85ff1aba17f46b785df0bc22fb46bd85b10e421f740f487d90f5624f442b952515f513d6309850b09ea176413744f58a1603bc2ff9585025a1b9c2ff80ef0a1617f46ad86130bb617e43ab84f52be11d5e32e86990e95142e98981f103e65122197c5370c99065e2cc864c81df03bc0cb850b065e17f42ff857f2626184c11285db17150cbe2ff832f032e142c077943f0afe2e4a197c12d0a2203bc3b4873f0e961c34387850b032e17fc3ab8f9b065e24e43738bef09ca2a3249cc5f90ffa13d60fa9312865f04b428880ef0ed21cfc3a5870d0e221c3c3808ef50bfa17e42ff89390ffa01e46cf8d9701fe13d44738889065e0cc41bd83f91b320d746cd49398a1603bc0cb85ff0dce4c4c112857f171e139453d4757832e09ba39fc65d02590f5e3ee81e903ca1f642ff8b69171e0ffc35f83d72a51142e0778769032e144409685fd0bfe17ec6b7850b0e7e1d5c5f6875d0e9619a433187ac8ebb1c3c3888f328eaf17fc2fd8d7b0a2217e42ea8da10eba1b9c3ab475d8bfe17ec6bd8d772aae58b239fc50b01de1da4288812d0e7e4e9c32086630da91cfe096865d025a144428580ef0ed21d2c2fd85ff032e17e42fb873f15f613946bb86e72be2118410384d08e7f17f42fd85ff032e35bc09687110e1e0ca42858d7b01de1da42888a330eba1b9c6bb86bf0481142e2fe85fb0bfe065c6b78511025a17e43c5873f0a16178c3df893909862c0498184cb040e0934af893cf002a36a4220936a960317fc2fd812d0f7e144439f8a491496518a49cc12d0cba17f42fd85ff032e35bc23b812d1492292c39b864b2c6e1a146bb4733825a39ac252849d1bde3274724450b8bfa17ec2ff8d6f0f16292452585110bf21ccc23b893917da174c7a5850b2a222c02285cf4b0bfa17ec2ff8d6f0f16144428585a507ce2c0667e83f11a3d24e63c587cd0cc6064c7ba87111f42192c10d81db03e607d4aef84d08e7f17f42fd85ff1ade1e2c09687c30f821ccc3d68669283a1aa670e86a91fb51cceac487112985098e0ce879707cd03be58085ff032e17ec1318bed1e1a04b439e8d7b1606065c5808f0d0bf617fc1318bed025a1cf46bd85d501de14442fb8f4a81df17fc2fd812d0e7a) (ReplayFast.packedGroup 6 0x327422088e30092048c40c87bf26260bbc1128b7882470774096866907ae15043ec81e503d217f430087dd01de020c2ff8d3d088201244718c9d1a1a1c846a685f50992130c091861b16f2555c17741dd810603bc09687210fba18042fe81e903ca1f642ff81dd1a7a34341eb84f51a9a132498981230c361f8c6a581fd025a555c137833c83fb16c4686872129d214dc9938bdb276a07f422e426f81de11f49c086af04dd13d6077812d0f7e0cf49c0826e8993088c5ed8ae50b6211ee1ff80bd032d0f5e30080ef0bfa020c6868613103e360a0eec12d0cba020c6f480ef025a18042ff81dd0c76066c0f8822507ae4fc45ec43d7a7e2090604184c701de04b439087dd0c0207a40f287d90bfe342c6a28b7707fe132469985d90c264f8c40f83af08f635020eec0831bd2131c077812d0fba18040f481e50fb217fc0ee870f0e2209046858bd9049a17641eb4241825a1c340418863048109366a28d330e42175426483ff16ee57346a186ed065e0e8c66b4241825a1c34388870f0c82020c26380ef09f215a40fc81f10c3616bc9ba955704dd077604184c701de04b439087dd0c0207a40f287d90bfe066c112822303ba09045128a37133e25fc50284f709922882120c5ff0fb207940f486010fba04b4077808303ba10e40cd81ef098e1e3c32582410bb209343d644c790322432120c5ff0fb207940f486010fba04b4077808303ba066c11281f50e4217e43a5881d0c261664120833d0d561ff43ac8d331a1635142648b768483020c40e822303ea03bc30085f90bfe2f64544875909ca1ff43718bde83bb066c111822503de1c840ee82070bb21d2c27c8d331a1635145bb84c917b1081e2d587e10c2507762ed931a83374c4c30a81230f7617643a5408381de04b430085fd0bfe17ec6a38d3f145628b439f81dd17ba020c22d845908ca11840cd820716f609040f581372761090630085fb01de04b439f81dd0bfe34fc041845908c22f7422d84650336081c5bd8153098e15a438687590e96343c5158a2d1a6e17f46a3878f0b5e16ac28093ed04822c743e1849d19f20fc479f44c78bfe17ec30080ef1a7e04b439f81dd010611642308bdd08b611940cd820716f6054c5168a2b0bf21c442af864b098e1d2c98a8363078605ec0fa93fa898f17ec30080ef0d32353c2728ae6840f18042fd8d3717ba1c843ee81e903ca1f6410384c70e7a354a0cdc6010bfa17ec6a38a2d14561e3c2ff8d3f0fba07943ec819b16f61ce427a419b89ee28b45158721276a1d646a8819b0b5616c42a285df02fe354c1ce845d1a1d066e0cd8129276113d62fd8601145628b432585ff1a7e17f46a384f7264e336c3c787210fba1f6427a84fd1aa253f4494892b11162484ac683270a0606740f58cf90e8e05046a9854b07f216c43d54503945a28ac3c785af0b564fb42d885df07d6354c67c83f90f5513f627b85f90eb21de4a6d8d9903f21dcc35985ae898f25842008c78840f18042fd820684df131c4f08f7683d7066c5c24169808638a2041c5fb01de18042ff8d3f025a020c388870d0ac9020e2fd80ef0c02077439f8a2d145617fc69f85fd1a8e04b40b4826f03d6054c041874b088217ec3008bdd00a60124027817f1a1e2b9cad9835d017a302c70041eb8c0217ec2fe8d470bfe34fc5158a2d04de34dc5bd81eb1ded09be21f8ce683d717ec30085ff1a7e3d4c66d8b7b09ea2f742fe8d470eb2020ca7881571a6e045c0f587791c7907ae029814282d317ec07786010e7e28b451585ff1a7e17f46a3812d08d209bc0b48153293a023404880830fc61fcc67386a114521d2a0b4c73f01de18042fe85fb1a8e28b451581dd04de1e3c23480750bfe34fc7a98cdb025a1c843ee81e503d61f645bd84f509fa1d646a894fd125e24ac2bf884f124234dc0b484f719ce0454021854b0b62177c6a984c70f4d13f630085fb16f62f742ff8d3f0bfa351c2fc856b29e207c410082031a6e045c2bf8d510ef21dcc3788e3c89eb0ea41d28d4884df18042fd85ff1a7e17f46a38761281e1a24a788b7b040f35442bf8d3683bb077431d84f483bb13f413786010bf603bc2fe8d4703ba178c2f08d370e7e28b4515812d0f1e192c388832926ea131c36a820689fb190427ac6010bf603bc09685fd1a8e07742f1873f0bc236943a544c7894a1274702426f8e7e03bc30085fd0bf6351c0ee85e108820124009812d11c632742f18a2d145617fc69f826f09861e3c5bd82ef06fe0ca4388874b0d321b4a177c2ef0e65130e0a98479844205ea177c2ef094a30ea177c1631bc509be30085fb0a0a34da0eec1dd0e7e18042fd80ef145a28ac2ff8d3f0bfa351c137804f08823ce467384590f1d09be09681dd11c618042fd80ef0bfa351c39f8a2d145617fc69f8f1b04de4fc43c78f390d5109be3ae8193145a28ac126863905dd077609680ef0c0217f42fd8d470eba064c39f8a2d145617fc69f826f0f5a093431c82ef06d207749f842ef83be1f0436a426f825a03bc30085fd0bf6351c3ae81930e7e18042fd80ef145a28ac2fe8d47025a1eb4b0e824d0c724dd47d4424d8f1e14042d64197a97e1eaa077c0ef0e3e130c2ff84790bf6065c077812d049a58ac40d88170e9509362ff85fb08f203bcb1b8d77102e03bc23c85ff0bf6093426181971492292c13794c708ee)))) (q (q (ReplayFast.packedGroup 6 0x288c8c989dc987f0fcc3c181849877558c1bb4be197c22a7a612d3bd184930be5d7831f150530ae3de87b50ff9304668385f6981f198c39a4c0babee14325f7c2130b7250125f3cbe7213600ec8db4be7807201048724be38d561ab43fe4be18632308a5efc6592add2a4e3b29446950b2a149928adf07f62a4a39ad3c10c961ac417c45018d5e1e4c33185010e6a1b525ecc3150632309a56ecadd15460c4c55d4b9f83a23cba5ccc49d091646da5c2d4cd197e2e123efcac3169615e43ef4b8f892249425c2d30f05ed2e0640e945496f314a44a84b6b8e2214325aac0ab015a1aea5a6c12702f9078e0f18c9096532d2c3ef857f15812c9e110812502f92c760f9817c960b34b4aed8c4328592c0e1dd92f496032c048a4852722a92c06294852b24e52bfea66930e95fb13ec2a74afb964e2ca2577c57b0ade30fa576c1570ad12b96921851724912a368b1852322bd2a2629485272301295615d82b70d6e0f9a524c5f70be628f62cc854e946f53cc2fb497f8d6225fa519c6551f7928a621a84592b4928966088ad886472854191895894433bd41b64a0589b230c24f0c7050661267e79e80c890f7146443d400d879e0034156497f9c6a0ae405582fa92c309fc4a8c6591e3d24f6373911292731d642b44935842616e4307492f8d623bc2495c1512a9524a6a17811c921b1d94acd440980b61022264c4c9282902e628c80b88237046c25584a5242d102613e8408916319ac067459f8d6a167c2414863865a504c23f484fac2e230a315c5572429189e28b921c889f09b49e5806b05f1046e08d84a5095a48b41ea912e8237129408d846124410ece381953c82370ecc28884a5125214d4915884f0173058c07c8431006e01742ab88630c56189c22788c7109620e4007811b017201ea431c16301f200dc02e855709e2243447343b387660054b0943b39162218c72384a50766467c915816301f20a92486c84b1072046c05e807a876724a41d984a509322432494c4a5095a48b2458c3b3094a12642568519116248b4486c83b244922c6252922a8767129424c84ad0c8218cc22080130766146491692251eb648aa1d9c6330882004c320886300ea391c08a84a5093212b40b1919f0ca60b94916922508c23d6c2409221245630bc07c89350aae2e0c1d9922f02fe0d749054863894a213e23390349077166428647e984ba0bea3eec147107656323ecc18707f206ca3eac5c327b91eb62cc8f7a8f53181ca4c47938aa63d6c2a7475d8a821d5e33484408e0f195c383474999a22e7a3a1c0452c211cfe2708f6e8e671ccc5cc84d716f51cce26a8cc68de316d423686e2866f1d7c19b839a8dc7183ca5385968d531e44a91464d89c64a8231bc637222243bc24e91088c93128c25090ec8c7f03fcb0546378c6e127c25592d68c6f4ae425292ac8c231abc24145a58d161a5432545a38b46431c86684872195168e2d19241091a48fa2d1c49f26f1168685082c9216509be24e826e8a172cbca3245058a2a149c88645038c7218c435044fd8c7e18dc35044f98c8618d436644f5846a5762264d32725e911ee7a9951327cd1176211881f0dd21ff219ac33507250f5e3f683e6867b527c0eb42ef812205fa137c43b1296127c24d910e8483254429485192561081e39e8fd683cb07941208f7283fb01449c441e59f82079470489db1c3e12947ee41e59f5607947ee848b1f8107967e081e51d4208143fa81fd286e119ca59828b052a1a7cae08de101e23cc41cc8aca83fb3f042468e1e83d3138463c41e584823dcc1eb81fd1c123eac7e081e509163f720f2c07504823dcc0fe8fc103ca38247d582050c0607dc30494b308c23e4c25b81e90aae3f3c29e8e6702f6058c66541e98c06181c3048d3f09c235020f2c2411ee6181c0f286571fc6119c6f984610d3a37847e08fcf1f260a040788557153907960f2826f1f82081c6f0803303d208fc436883701e201f2103c241040d09be120845d1ee5090630481fd0c0a09049c08faa8483121c7e0420788ce3dca0fece1f1dba3eac2468fc083d3181c304805b00ba386a0f2c20703d2079433182d51c2a3d320f2c1e503d30b0477941e583ca0b5c70f41e59fc609040f281fd03d2029c137833d1e1e11ec43f8331079a0bba23dc03d0cae21949a0845d85020f5e2338de0867b029c19e426f814e07f47b9826f1e1e0cf61ed82ef9c6a081a137c2411fc607940f482070a6600f432b8e35079a3284198424183fa399c16b8240849b195c74a95348483387c0538ea8840f0b647ee41fd85aa3d320f2c0f901ee07920f4c7050e0607967878caf1f9d07762709606825b04b489a851b226104b6299851d2461048e625823e81df0da41ae817c8107020c09681dd024603bc0cdc4c70cd2185430981ef103a081c388853b0e9503be04181231bd2131c09681dd0cd203bc3ee860103d207943ec85ff0bb207f46858bd904820934112819a83fb04b40ee86690106048c2ec8441002603bc0fe931303361f8c3f086410e22120462041fd83ba04b43348083024617642208049002e004c64e85b111c637a4263843301de1c843ee86010bf207a40f287d903de07c40fa82250c224fc40fe82ef0f1e0dfc2d78711274e192c3ac86ab0ff907f658b8a7916ce11ec5c04123825a0774334808301de18042fe83d70a82) (ReplayFast.packedGroup 6 0x51b44fc49c3886e10e4a0481b113f651b452341b1842206240d84627886a10e4918855724450d46219843706a227641a786272452430c249921c8c4f0d444ec81d30c4e281c1ad8a0b07da04544fb86430c7a04ec31a8647130a268c506834f086610e44e191992172486401c870305ae54f24e1c65513861c0c3959391123a001476d4a0d841a16c421984370b02292c2ec85e5148e294c0c4878110022f04ab086bd0ede4baa505c9d90c4e074c4fb813b06b60d3c659843508720a845058bfd216a465c16b82a6941732cc21a8439054210cc5fe91fe940f0d3c50340bba52e10d421c90f50176470a503c35b0c5610d44e185572336480491180410ede40da4e1c439138527de0148019086a10e40a189a1069e32c451c862b12c627dc2ab91a1017642fa4fbd19b217602ee05d82a68c5710cc21a84390c5648624f4c28312a127661a893f30c4e2714404831912c50d46313836906ba0d44219843913b227a42ab89f7233242e489691ff007230a4591816510822374278862104fe550a4fbc9d913ee44ac4b0911493ef10dc07c89f72122124c8ce49f78cb20a9c60c816505ae42d24f4c433086a10dc90f9215092642ea4ecc433087248644e1d1a112c24812313c4390c4e145429489c306d20d4489849c38c4e149c28a84330872359c1a792308c4f10cc21c89c31ace0d3c21984390c4e48624e1c43308720da41a8912d0a3248624d6c13b0a9d269621c843312f9267621b843914761064a678c4b0b4e29140f787e10c3206124bec13b0a95256ea3685f492170fc4404490582920aea468c425101108fe32c823e919f4cfc21e48cd8fd61f843be4851902a509212dc67104b5203e3f587c88fa724cc3e98934901305244ec47d98266075a257c435086e1b9a10ac215095e26b23ebc5db08311dfe1c6826c8ea316042bb8a351966289a351c435087217fc3008981194a289a2e3c1a10be515b62b68a63101e299a2b6c8091016298225cc433087212ce09f854a895f12bc53244b1886610e43a08548895f16e452e4419886e10e4351440f8c6a190c36a432994ae27f41fc9560842b08542e185cf14ad08564d485b7134906160c285d50b9e28fa0c2c9a10b8e26a20a4c1490dd2285a0a4ccbb140e256c21b843909b205244fb946d141e11b46658cc7086e43e20a4c3291426256c65d8a0709b2052456a8a1e829305241948a1312b632ec5038a17004a006421b878329062674063820f017a175c1fc877f21fa2144236889b030a533c50741498652284c4ad8cbb140e285c2078a1f02920854257440f92b6136456a41498b62106465d8a0701aa180421a843708721e0c207899d030e0fe43bf8851113623c44168fdf028a283c0c285af0fd615b45068149095f56844be440f8f0616c440f8cbb140e136406a85dd0bce283c505846d1fbe23dc47888d111ae24dc25f87d7095e1af49a4432992b632ec50384d90c8e18d42198435086e10e410e890b0b62103c507946d13ee0ca42588a1f100a1e0c307890110a6248425984b90ea2286c3bf899d0bc2282c3a587230f4e124494d477f817a1f623a8c699142d12ce48585b112b632ec50384d9043a12c450f88050c1e23fc21c8437081e283ca3689f7142e1804a958ccd086a10e43a8874f13d20a8450644b1887210dc2078a0f28da27dc302890b0b62256c10e8cbb140e136450b80d50846205c7ba878b0bbe26743fe85af141602f40c381ef03f212c450d880b01e64ca403a8115022e05ec4be44b18eb215bc5064329881e283c48585b112b6087465d8a0709b203540128019086e10e44668329096212cc402877e8967256c65d8a0709b2242c2d880d5043a233419484b1081e283c50b8025003210dc21c860f1202214c259877f943e3dd42ef80c71416145487d44b3887210dca3689f70b621f644ce85e114161a642bd8a1a865332ec503895b01aa136410e890b0b6223342078a0f086610dc21c80b7017a26743d785e10652287c505877f100a183c4808921095e1af49b544af886e10e425787a70a364b02207c90b0b62256c10e8cbb140e136406a846d081e1af44668cc70965233646688d111a6241466284be881f32ec503846d121616c44ad821d09b2285c06a84371996335c30788ff1202234c47888cf097e3f7c4e192f90fb627dc05f8a1f126643fc4ce82dd081e436266bc80b199b1a6450d4ccb804a0064064490b92b6285c0128019019232ec50384d9086e242c50785b508da43f4663c0bf1385242e21b843928da312ca6785a713ee26740fd878b2846287c14e890a942f285c4ad831d13852b564ad8025003210dc2f48ad5133a031c50780bd26a917762ee8c4a95b71cec56d4cbb8de610d421b80e909a532d60fc81f103b532ce3ac9566996310d421c8ca582a6159a3e8c7d1251e47d416691b08fa332943e891d2994b0b2417191fc8dcf1b9c2654c4b8326533a4ecc95b13860c0c4ec4c439342310c0fd8c4b147e064c51d8435086e1334a848a229897258c5059483064a2902620c435086e034c06a8c409887282ca678a3b189629142df8c429897312c2f48a3e994316042bb8ca114861d6451c4ca18aee559c51c4c4b9896260ca678647086a3284521857714721d64ac84ca1989616044c14c4b844204cc0ed4c43948a18d432189c50daa0ff4362928e9883)) (q (ReplayFast.packedGroup 6 0x45439dc74727e51cbe32386350c8618f40d18a531032179451c857f287e26120d1c1a312c91b8e27c936a8347068c527824186220c940a489de8347068c20089c6834712bc9a78a26817707b41a884370176090452881a3147217942ec8a53148e165c3138a2708da436405e89648c4f32ec25789df12ca0c44527459787fe20220d1c1a30c4e20220d1c4330872068c2cb926d2412452428b835724e5189e288881d034200a4219801908720ffc529873d1ace50fc0a14241817606841a886e30e5e20241ff83fb048220241ff81a100520064313814306ee1cec3ce873d1489189e11295cd0c4d1f5e4ad8a028f5710cc21b84392592124c959462b886610d428a85170aae4a6a282c43308721414874851721dd189e40483ff295a29aa120c029003209040a1836306920f1c313862b0a4e290a120c43308721eac5358a430fae359c52d87bf069613ac120811b217d1eae1e389c50f3b10cc21c85731ace1cf44cc473b932e15cc521472f8dc602ec2f288090a220ffc01280bd12e11b8e1a881ae8b2f10e439740bb83da0d4405d859707031c1c0d7c3810dc606ba397c1a30a2a149c906914f06ae4a32383c1a1086e10e4397880907e21c1c4fc472f834210dc21c856f10120fc438389fc8b2f06842d88437087228e45288a4b1012165c1f889fb0e0f51b42f745979012204c0688a270346165c523818917de136c34c8a4e8b2f084c21b843928da27ec0c384d52809068e21984390a3214a493640bb83da16c421b84390176068c5258a47042651b42ef89fb14a61e0c7d6880507f21fec1d9c89b022a24dc9f987210f55068e05d851106a2165c0d181af004b0094321843308720ecc2ab909f21d20a9c1fd82c902920aec85843b3804a190c219843521c6426415382c907f6241485641a38a2210cc21a843708721cec0d183b310ba157694f855725250ece21a8437087247042ab91c48347069c2888433086a068c2ab83b30a8a446c42e91568767155c2888433086a124c8da929b05c200e41d941a38a2210cc21a843910ee15140d191c310ba4a5a0d1c1a3042617fc2ad855d0e5e20142008493013210cc21c91bb1ece4acc01c879d0e0e54f44328629117e3654217472f886610e424991bb256600e432b872f0e0d21de0d384330872457488e885d85c20a9a39dc3810dc7124c186c433086a10e41864597886610d421b843914ae51b42ef89fd14ca0fe41c081af09260c36936855724cd02ee0f683510176292c4048597035e037e05e89688177037c0f688090176034e51380d192ca0c942578a4e81770d4406f88090aee0c3405d80d1035e034c05e895e81a732ec05e895481a310cc21c86e30e76153c0698cbb027625d205dc577086610e405d80d10dc61cec2a7855982762532069c13b1301034621a843701a60344266895e835f10d421c90d70aae4372069c0d30702204c20b8213031217f442e882d10a623fc772848d1269034e21a84390ab2157493c40bb8b16068406985f3082e084c0c485fd0a2216c421984390e76153c08a80bb10ba214c05e81ae817710cc21a84390ab2157405d430d946a32ec4b7830d13cd1f4e219843508d21a7c00f46e387fe29ac4cc874102760f1c1bb40df8b1606840f683510b6217cc06f8a4b101211b41c085978c8e18d4321863d10ed0e0621a8437087249d42ab927e81bf0624109838101be202426a846d04260624409860f11fe23c42cb88d30979165e219843914a21cec4d644bd8b2e164c3ed85570979037e32386350c8618f44c2846d09aa037c4ba81491026183c37188ff0fb6234c47884bd0aae164a06fc46d083a3f9437080df11aa236c47985590b250e0621984390aee294439d854f022a202426a82130312204ca0283fb138d07b62d88435086e10e415095670ace32cc658874d0fd61fcc0a281f9040216bc2698bfd0fba0e04447888b1152255c4cb8a5b146a241c4d5820d031207b44f381492ae229ac4818a6308da13543e94907996610d421c8567040210dcab387f309a628d40fc87eb0b5e296c65889970e9a05143ee8381111e241c0f887e313aa4c4c53149d58afa086465085eb14d61354a85495786a210d421c8cb10ace07c40fc888d12ae16042bd898312ee53b44b949778b6206841c2495786a2223421a84391962159c0f881f90b62263c2bf8a3f29da0e12481c5e513ed2236ab387e3086a10e4abc85668fbb10d421c856703e232c465982a112ee27d42c089ef0c3627cc4ab8325062205244ea47d3920e229c3e94385870a10d421c8567040210dcab387f309a607e43f585af0542191c31a86430c7a16044d489ef14ae28b41068189083656341d485fd0fba222c06f88a913c605245e8887787f627221c2c4350872159c10084372ace1fcc26981f90fd616bc0a2874d196232cc1508555131225dc4cb898112e6263c26a82130312202c236860f0de2240c47f87db111a234c7a383851fca12f41d3887693ef10d421c85672ace07c43f18cb1196627dc50389970af64c4c4c74a07886a10e42b38201086e559c3f984d303f21fac2d78cb1196600a400c857f0afa296c51a8a630bd2050c4d5896f022e02f4236908293ef10d421c856703f210dcab387eb0b5e08046588cb3054227ac52189831476106c65085fd147e17a44d08963041a062462087dc93b3) (q (ReplayFast.packedGroup 6 0x10dcab387eb0b5e32c46598350865713e43238635086610e4288857f0e9629ac1958a6681bb223406840d9886a034421c856703e2186c05d80d10706068421a95670fe610dc21c85670402134c0fc87eb0b5e1f7420d8145196232cc2d88429086617bc28883c1041a03645318a5b146a13542368be7001e23dc47888d711fe525430789e71026052206cc145086610dc2c08a57145a11b45f380d909b225a206cc1890bfa083420d8429001e23ec42d80d512d1003e0c4822f1266164c3ed80ff2a82236c47380d901ba003a1e0c22f085210cc21b898f132e26244c086a31016084c0c484d508da24d45f388ff11e220b42c980d901ba03fc4139540870710d421c856703f210dcab387eb0b5e32c4659819704820d4628885ed140e263c197c57b132d090621a95670fe610dc21c85670402134c0fc87eb0b5e1f7420d81450e9a32c465985b10482263c4b98983132e26244c086a3101617ac26a846d13321e04a8b888f121e1b844ba814907460e0a120c3270b6209042c089a9147e17ac53283118c8e18d4321863d027e4fcc4e488090e421b149b04241886a559c3f984370872159c10084d303f21fac2d78cb30b62298c4d58a5b146a275447f88f11fbe51145004197886a10e49eb856681a3065c51c86470c6a190c31e80d1130a15fc3e98a5081a3034452581edab42293c120896481a3065c51c80bb064e16c432386350c8618f42be857b130a29441e089ed03da268c10f880901a2289c682809112ca26d426e839f26b9087e1f6880907fe294c39e83c706dd07b60cb8a390af62944321863d0c6a191c2be898502660f1c17781b38d324cd20cbc5b10c8e18d4321863d03660fb40f68a53062229444008197149616044c281871346074c2f093f3148e1c843c095c1101226d410f83ad065d061e5258a53100210dc21c85c728da27ec0c3864d12c9065e529880107da16c421984370872179c2ec89a3148e1e040c48965041e02f43ea81970d7a1c843b7854f06b64baa188c1b303da294c1f685b10622292c2f385d91346291c3138189144e11b49b988fb10b254944b2431183660fb42d886470c6a190c219863d087220243a088d30a9e268c08a813b1386261442988ab28761a7c4da41ed87da16c4219843708721f0c3e285eb0bca177c2a789a31496291c08a821303124a8ca028813101106ce40481ed13460c44528880d06a2294c35f83ff0422144405d85b1086e10e40d98a4728da17644fd8a4b0f06034451384d528b2271a0d9c3ff0422203419381b32ae20e743b79561022a0db20d9c18907fe08442198437115e22ac42b8921138606cca6a80f7054a567a35fc3ff042220342d88581075e292cab885d9115e22ac5238857114e24840c481b326e61264a6a435183da268c2f2879d14950c460f689a3017616c4404831114a6179452588130f390c4619383ff086610e43a0854f06de04541ce89c3294655c20f6c5b11116179c2f08a53148e1e0446980d394a6292c40286470c6a190c31e87d8817716c432386350c8618f41a881ed01760c444d1888b14a6034c2f385e11496291c40287810d7e1f665288581130a088409a81d727e607e40c8872102fa27ec1ce8965101208741f9832e8d7f234c069c88b14a6034c40483fd138d177652784f906571afc96d40d39472222c52986470c6a10cc21c80d314a21d2c391928d0a2a49ca069ca390c8e18d4321863d065626140698808865715f45c08a4a81a728e43ec832b0bba291c23680d28fb310cc21b843911a90cae110888b06561f62445c5eb111628e246ad27f0a2a49a2445c6430c7a18d432385e9149615f44c281330bd2292c2bd8a51086610e439e8d6690ef15c4531485d90ba28fc2bb898290bb15bc2b9898e897b29942b78a4486230d4405d872f086e10e40d78311097a14442b785ed14ca51b443b44bd86220d440d784bd10ba291225ec35101761cbc0d787fb0622222c46a857711e6265c53581350442075c0c884bd140123ce1a880bb0e5e234c3fd48d594c628fc469c13f0e824fca445c5790aea263c51f8a65026a08840eb819110ef27f425ec3f310110c461a880bb0e5e1fec2f583110ae215d451f4311886e0d4405d872f0ff61ebc2f585b103ce15bc5318a5709d61a64188846d145a32ec4f24311886610dc21c9227253e43ec294852722d60d5c3d541e7948628fc51d869903bb202410f8a4103ba138447f88d311e20c4443b8a2303ce12f243bccbb15810c462368a231976277418889628ff726a42b785750aee26844d580df12e51cbe39787fb10ee20642f4943f12e521de39787fb10ee29144cc85712b9a29aa43bc72f086610dc43b85711342088c30d86e290ef1cbc3fd86470c6a10cc21c88771356290c3a589970266359a43bc1af0e5e10dc21c8b810bea51b440483f31335217640483fd13890ece21a843708720eca3fdc5730af226845c08a428e5f179c2f2872f12e615e43e989aa87674b1c2ab92ba81bf10cc21c8741135902ee1d98351035e037c05d83b30af215c401280bd12c61794397859713311cbe21984372b421b8a06fc0bb076615d42b88351035e037c01243b3817607b41a8872f149615ec4058a391496084c0d085b1086e10e43ce8a530be651b44fd87fb07f23eb43c183b28f3b25942ef8a47031216c405e84e32652) (ReplayFast.packedGroup 6 0x7e00c8029001e007c0f3813301b2580c51f40d983ce003c3238635086610e42b88d6714c64fac3a54029801e10cc21c81350a95007e00c800f0c8e18d42198439035e28e452593eb2b42294c3a585dc8033003c32386350c8618f406c801f130a292c00c943d097229442bf8a388033003c06c801f1012190c31e86350c8e261421984370872268c00c85490a9612c4528874706c60da41d78a5307fe48dc91c848f2475006606c801f1346190c31e86350c8e261400780290866006421c8a390286045c8bb915f0a26457200fc00f003e12c4af0885c803f037440481450af2007c533832512dd0516404801f13260c944a640d9801e065c0a284b101b1051600781970c8e18d4321863d130a16042588a5081bb263c2bc8a6281b315d42bb8996803f568400f400f9996003a069cae50a4e1454931400f8c8e18d4321863d01b2182c0a2832b001e15d42c0898501a6268c06e8a5302761cea06ec7990b2e061a069c0d9001e15d43b4832b028a037430585b10bd617840698a530f02291a007c00f1011068e11081d703f205f2007c0d9001e0cac5288577132e05144b795c1063e26ea007c1a3001d0caeab387eb086e10e421a856703f216bc65980d90656160452d87f30402134c3a88cb101ba0a840f88bfd028a182c007843329da26ac23685f30e8e153c1af835324720f9c9f7432b886a559c3f984370872159c10084d3196632c406e81f10fd607e42d7814501b2182c4cb89891302202ca768973042625dc0c484d5064e1bc41f3878512f1051606c814503ce06bc65881ed062315f419741ed9942260a0f3c56f0aea290a0d7ca390af629420a2c0d9196605140cbc60b0c8e18d4321863d10ba28e42be8984828b037440480d90c160514099869f0d32065c2b783811341065e65989b50642293a0a2c3c7001e0bbca0b40dd81b2003c219843906ce0d949f98d671942260c65883c11471036606e814501b2065c1d98a4a81bb051406c81971496003c219843901ba1efc2a7813b131e15e453181a38d3e505a0cbc14501b2003c2d88433086a10dc21c95670ace32cc65887dd0fd61fcc0fc820114c6263c1d485af09a6295c516819708da29942f589a9070a0c9c3a3891b0a9e27f41b2835f121648e20cbc799028a036421a9567086e10e42b387eb03f216bc658898f1966298c2d883110be503662f385e501b206bc0cb8cb11346068c5294197835e03642ec85e50bce003c32386350c8610cc31e84370872079c2a7835f101207b40cb8cb3103a1df44c289a3148e189c3ad83ff144e27b423683a12471065e2f280d9001e10e421981e70a9e0d7c0f688090bce18d43218435086e065a0f6c6350c8610cc21a84370872294c150856719662ff40f892eb0c361b320f3c0d90bca003c31a8643086610d421b84390e820d840f38a5314d60a8465c92eb003e1b320f3c80901b217942f386350c8610cc21a84370872065e0f382a117fa4bac0cb86cc83cf191c31a86430c7a26144d186bf14a106be007843308720d9c1b2854e81b3179406c86350c860374ad086cc828b05140f680d90656079c20281af0706068421b8439148a17d41fc89d8880b07b41e0c6350c86101406e41e7865607b431a8643134217a40f3432b83da003c195872f03da15c432383c112de037405e93a70a090f0600783c10a2a149c294841d06d6103a20ec437087245ac2499086881f1eac28243c183da003c1958809034210cc21c830d0b2e0fc41e0873d1ace18ac1af88d124850f0621b84390fad0cae219843906ca0d9c6b341ed865632c40f6432b8fa610d421c832b078228e2195c40f14a2265c503801f0655103e32386350c8618f421a84390afe26141e0d56706a3159c3f19578828b28fc0a28a4b196632c4531857f131d051651f857114c61a6434f8a61136e0c84404402587920bba007c4330872003c0a280dd004a0d4442e8a3f0ae2298c1e087bf0f8a359c0d78707026626a21a8c025001e0514219843906a2153c2078a630af204ec4c7440f887210cc1a8854f02761f4a1e0c69909f10d4600780dd0f7e0eca0f3c6d501b9009600785750ade03740a285b10c6a190c21c83510d9a00943fd85eb03cd009600780dd0c6a190c1a886cd0f8a06bc3df85770ade051421984390e0e153c2ac80bd0049079e7ba81e68767103c06e4351801e15d40a286470c6a190c31e8699095e25bca738351017e272a1a8c4350872440c2ab90f28293105c20e814913c5090636d86dd145a32ec4f14145801e0364ad083c109f203762198435087203740a2824109320d4487440dd886a10e406e83b30926442c2ab90f68783003c06c8383844a52b21a8c55721c509062198435086e10e42ae4145895612440a240dd886610d421c92b10aae4a6206cc0dd0fa603620a2c435086e10e4878855721f5037621984370ae215e44c185e50dc6007e2198435003d03662198435132e15cc52185e501b2007e234869d003d036621984370dc5034626d86db0df102ee6508a3e801f10d406895670fe610dc21c85670402134c0fc87eb0b5e1f7420d8145196232cc15080bb0b6210a421980d901ba15b41a882410782068410685f30706298c52d8a3514ce138449a846d11fe2f9c478800e8707068421b84390b5e0c9c2c08a2d14c21b6c48d889c86a310d421c856703f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c0b44023801e008a31ac00f0f1d18ae0078ce68c4f003cb1041eb801e07aa19ec00f0679185e00795dc8bbf003ca4f45dd801e573a2e4c00f0ea9171e0078854824b003c09245bd801e51ba2dcc00f2ba516de0078cc08547003c15145b3801e514a2d3c00f152d166e0078ce88437003c10d4597801e3c8a2c9c00f2a01163e007947a8253003c094456d801e4d6a2aec00f1a75156e00794b08ab3003c9d9454b801e4c322a4c00f283d14160078b4e89f3003c9ab44f5801e4cf2275c00f1275139e00793968493003c12444db801e4bfa269c00f25f9130600786d68057003c01544bf801e192a258c4b123a912f600784231e7a4df4a6e44b9a61e218c96e95f489671c642cd850e89630b5c16c9110865718cc195423f808208fa257c6e90fd11176301845c866b055419a446b814e535a041c0831cb110e60418f62886f020c6ea443581063efa219c0831d9510a60418f06883b020c793441981063bba20bc0831d2d103e0418e10880b020c7e143c181063e721d9c0831f710e160418fc68703020c7c3432f801e0ba40a5941880bf17f402f40f3843a03ca195c63b15ad0ca621d955a86470e84a7243018a5224a2165c14b06020b2a188c11b21710c3ea4189d086072064a45430186020c0c4ac42cb937e0b2c0a5869d061e2732186c0831e890b2e4df89af02950b1624a90588543186c2f9414b85420b140a5831105961374194896a82970a840a58233046a4d8c4b589590636253a0a5c14b064626c4162814b061a08cc118829b012225ec2c0869f14310c361e183c518c9052e162832305420cac19283cd05960ca44dc830d01aa08741188233046a1c6c17a87f30db21fb40fd820129b227c40a5839d07420a6c04889908297204c20b88b326ba22bc2d888d9098212fc221846b0ad616b45268a590ea6052c2c7432b85420c9411b8233046a1c6c9b182f50fda2afc4ff42cb859608cc11a9363145d0b1616282a10652297c4b3832514210ca6119823526c50c8e1508233046a4d8c191896b063e2852191c32106450c4616282a105960ca4188896686530b1415082cb09ce137c515431189b62572186c9cd142a0fbc4ff42cb81d21bcc27a42c585421c6c119823505ea07cca8e42a1937a275c18c895284ab0b2c86d4241a12a0b148c5421f85820b5c8554215842a145428c9138842b4504294924284272a8c54e8575153d07b633c829127bd079e38289270e55077600795e8835f4ffc61a4197807e31a421e4187a01640ec385906e830b139426b8a7882931cf42f64145826604ec2f741358fda1f2a098d25321a1037e3f587ca81bb4b3488092a5093243ba06cc8dd2a8102ee40c86168053237448e9534803f102ca654019903e1bfa007c433086a10dc21c800f00320a84ab38567196632c43f187eb03e218642d3801f005207b42a4854b01761d1c1b4836b06c6085406c8bfd247649148d3865910120ff412a40d9803e00646588cb31332160453540bb8872003c219801f003232c401484b303d900a600f8019196232cc188401f886a10e400c856703e2003cab387e30c3232c46598433131e298c2bf80bb0a92007c3a38a64803f003c21c8433003232c421a856703e2559c3f18619131e32cc531857f017615242a58357022a1c8421b87eb0b4e07e43cc8801097208544d48369041a0f9c19440198032037406f800f0032037466980d9003e28fc0148a65030a05145308241026a200c0f78131299e295a0a2c69901b900a606c800f003203746698a3f003e26a401484330872106452b84eb0b7a4abc293873d25b104d6007801901ba334c06c8241147e007c4d48029086e10e40c2859710060f1c0988a57299e169c0fc88cd01de0c3428a928a82630364007801901ba334c0a4801f135200a421a843909d624442ad92be81bb006400796030032037406c802910ee28fa06ec00f134903660148019001e10cc21c856f0aea03644be8a4281b300a42b7801f0032036406f89a081b300a42b7860b001e03641f6859710120fc4098881501ba27e439e878d0f9504c6014801901be12f206cc0d9001e10e421981350a921c842a58115028a16e40c48eeb10a6240409881870d3229a20c3d39d12e105162dc8213100a558209ac0d90b7204c410980290ade182c25e86990e7e2902098c0290ade006400784350872037434f89b3078e21443ad880913d60e7c92f8557249903760078ada81b30364014856f0032003c21984370872152451d85a7078e233206cc0290ade182c00c800f086a10dc21c80df14762674a6785a70d3e07bc0fc81fb0fda03bc34c84d314624a12014c019001e10cc21c802912fa28e2014c01f1346006400786470c6a10dc21c85110052292c1128619101204c43ff87e11032084452885a714a61d2c52383ff0baa1c8cad895608053144400f89a30032003c2198439035e172401480d9255e149c96c836b06d20d5c10f928a81b3007c28889a30b9200a40d78019001e10cc28a8517256e0dac1b48357043e49ba014c00f086610e409a401f8032003c2198439189600a400f943d01b2291c51c8a4b0b66037409ad17722be146495740dd8266006206cc133001e50f46258433087203642b7917714ae13ac8ae8525255d036600780290342310c20886990052003c6258a3b287a28fc25e85b703b9) (ReplayFast.packedGroup 6 0x150c79d8f1d0e06026c3cc813f0be511c63fc82090fce180c30387f511e211c4481862512161d0a3a6c69d05f62d1a312c8f108e218944878f3b0b1a07945ae8caf0a6a38fc77d8f1d0fb228ca3a1c7f511e21f9c238890f1e5a1df4303860312062bec3128dbf0a2216340f2860912223c8402e885d0a8638fc79487330e8613543a6485d9e5a3cec2888f1d0a9e00d47b08353116a217477d4911888609ec741490f91e211c4481890f12221fd43f3877d0c06181c1428afa92231fd447887e708e21df46f5876f121e181c301890315f608144a08279072e36d4193834d10d2370c2ab84251a45243e481847111e21fe410487e70c06181c3fa890b85160bec3be8d2a920723c410281f7030113ce10286030c0e07dc27949019bd6377428d8dc890ef04cc2f7462588e223c410287e70c06181c0fb87f50efa13ce0c0871888e311c42c681e511e20814301860703ee18140c081490e3111c62c681e51ca223c430286090a2215142a084711b7e36b46e48ddd01f221dc3288de5138237442438dd688e316340f285410a8a22742888e5111e2181430489011e5a3c7471f84310fb203e408f8c1910821894310865111ba1cec2798f370aae27047418f2500b611c441049018b1a07942a08545113a144472889011cc23db40b0890308123a1c1428eb4920716340f28e510c06181441a8839264222f408e8de7034219442f987bf1fa524062c681e50a82151444e85111202240c483c6050c12102441a8839264222f4591843d0ca239b472d89c1120b121c72a490391e216340f285450a82227448085110c0e18240b38905120620c441c8e33104622f4a0a843d1c9e18742ab9544920b07dc102858d03ca15140be89010c0e18240b389031c66505472795690aae24143a08b90920b181c1d68b689207144407c8c190ca207dc102858d03ca15140be87f50e821d1c1aa839712820a2c34e86d31db124062c681e50a8215142888e4b1646210442188dd106610242c88ed506aa3bfa47fc83526422c8a47dc8390cf523c614a88f091ef1aa425f48f1a74623c2479d401073523c61af88f1068e081430381f70fea18240bd83cb0736505423448f1877a236e3fc820928160bec17f48d99b924e446f548d7885610b47ac48698c0e18146dd8b091bb91dae77f80fb1d7d183e7bf8deb1c4e17e60199503271603f210ec51517bd03f6019805b04ee01fa07dc28f10d101966c887030b1a17e46d788a700ba4efc278844b0b0a01ec3b580fb01fa035426e821d00ca183a46ac05b00f603b474c48d38b1a2d140f248d194fa29ec2ba8a80919b16341ea81e491932bbc62248b385620fa2453ce9d0aae36ba44fcf1d040a1fd41cb8eff03da38b431f47258f321c9244ec89d007e00d46d6489d9c9600c46e443d19d3a0f44717488f86f618fa446c65506f6079a445c6070c12216a43bc1651831217646e8ed490b719dc22f48598aae204c766954090ab3cf401548279c6609dc6d648138aae4d42404c6572aa5200e7af8db91dcd1fee38187050ff63a723ffc6070c0a3c145848fa48ff732bc73e47dd81ee3c523ecc16302ca36fa384cfd90e123e623ebc77d0e311e3e78585571e011e1610281f70ef205f23c1c6410c661b422c6c7830f1e1f643c787830b1a180c303860908c2119c7c28dd10f0a3e7c30687331caa1cd47d285571a7e135c6bb478f891e12243c7848f0fae12247b247d78f061e1424b84891c2652cc3eb858d0ff2082410286030c0e0be418580cb0d3e3cac5a347d7891e125424b84890b1a1f5c70987db809e4ea23ebcf790fab196c20a478393b61e0a399c2050c0607dc304811502c605ec39946458cca1b422c6c6450c1218142c6847d0faa1f5c3eccf5f09363e7a3ebc7f90fce180c30384671ba21a7434c86ff1f3e50dc0788e930502084a3eace0d09463e7a322c6090c0a163423e86450f091e3e2338f648c8b123c24b8489040a180c3038f651c2652cc34e869908ce50dc6eb8e9905022bec79580ca8b1b181c30286390c8219143c785490faa122424b848f1eca384c2308f891cba16342878fba8fab1e3c3578f9f0946383424d8f5f2966081430186090d32119c6e88c130196539c078860d1e5615e453e47d380ba1d0a2c6c6030c0e18142c685571aea172c6b747ab8e061c143cecf6d195e3bfa3c7c7830f0b1e1425084951f3d1e167d884891f891e0e302860927021e0c71284a31f891e0e25084ad1c251e064968b1307e62c523bbc013003602bc049817718651dce02194ae8eb72a4c3aad5131ea51d363a686990ea71d445bf857516ed1d462bb889e8e9b34fc5bd869922f51d0e2ab816301f21614474882311ba3b42006c7050c9e1e84353872d123a21e443f800c8e7f0a549d1473b81f21474278409b8cb2010428d809a8e6b14f4710472f8eb21df2391c4f70acd1c665878f0317111c1e0388f168df31a4c34484be857702cc35c82ba8de3039c01546e38776510a370c221026605ea36ec18927ee55b4ab846d981521b5e02780c880030004005811e89e703e427946cd8bb218640f894da8d7f1c4429d93ce8d4719e4119865d0eee1dccaf886b7097d19ee0188df48c9b19ecaef44518ce201841758451119221ca007c00f164d192e00787348c8f003c6074643801e534231ec00f0e85169600785a482d3)) (q (ReplayFast.packedGroup 6 0xd741a58dc31b760fd438583308143189428480d70a22028206bc58d03ca0814301860703ee181438c887702f5028631280d708e216340f280d901420d6c1b185431eaa3ab47bf82d5054d0286284832708e216340f287ef0c0e07fc0508b9102c638bc739874706ba0d2c2a08d811c8a0f9c72587dd19fd0286284832708e216340f287ef0c0607fc302860901fa22740a28ead1c5e3a24728874706ba0d2c0b18c370856229c1e88ba11d0a0f9c73e8b7f172e2e6c4ca8c1900b6210442188051a022d8c1e786511042330c419818b0f4e11cc46a80a1127d05163f7860303fe05140b185771ce6392c3a3835d06960a9c6c68e4507ce0fdc68141458b1a07943f786030c0e07fc3a68e510e8e0d741a58ba10f1e0f9c104814516c503f62c681e50a6a15047ec8ead1ce603e42ab803302c603f206cc62501ae11c42c681e501b215e430786f90a6a15047ec8ead1ce603e42ab803301fb047c7138843106603f237cc62501ae142406c85790c1e180c1938575131618145ca860916f626343a784710b1a07943f781ff113a1be47568e2f1ca21d1c1ae834b186e229c1e88b9d1d0a0f9c73e805b1082210c4008b61079e2084661883303161dc423988d5014224c237cc58d03ca1fbc301860703fe1d34728874706ba0d2c5ce878f07ce08245b0814595f60fdc13b82a70289183e238858d03ca2d741b185431fb23ab42ab860e81b30c9c238858d03ca1fbc301860703fe03645c68163104e0d6c1a483630a8604fc7aa83e71d5a3dfc5f686f919f9209e2c681e50fde180c30381ff1c5e39cc3a3835d069615046bd8e4507ce392c67e87dd87ee0a9a06cc3270b1a079430386090b022ddc06c85410e6713547e440d9864e11c42c681e50e6622743ee8ead1ca20d2c74e83d11cfa036442047dd8b1a07943f7860703fe1d34728874706ba0d2c5c983e716be1e3c1f98b688f1f3d047a48e450cb2561a3a6cf7f1ce6153c32c8c19195e1f72399c7ef0c0e07fc1ad834906c604fc7aa83e71d5a3dfc58c8b5f0df30fd41534327840a07dc76441459eda155c2c840d78c4a16340f286030c0a0c9c0a280d68d2711a433b86a081af1894193834906b6045437c850908e216340f286030c0e3c0c38c8543027e1a4c4878e7d1d123a1407f8035260a4e4432a88b5117221fc46e89170662550406b85790aea2c6a349c6070c061424104828115f5082630186070ff2082434943278a121fe410482050c06181c0fb817b064e1a4e147874c864f180c2848607040a07dc0bd8afb079611c42848733040a07dc0bd87210c0e180c38c854f064e3c0c3498e2f1d3a39f40188163070e0f4473b88411046204c459469388e2142437c8733040a07dc0bd87210c0e180c38c854f064e3c0c13b869308c2209c07c8b5b1082237427885570f1e0e1c76148279c720e1c41343278c06181c78188cd064e058c73084611c9e21642ab8e330fe20a3c1bc83ca864f00cc30186071e060c9c1e582711d8a21b442488371f6601fc02c80011116393a193c327040a181c3fa860906f20e6c99c94151cc2393c2ab87f0919b38bc74e803102c60f4442088dd1daa22ce2308e8e8fb322cc73e47338b1a079430386030a1208140fb8b5d02f61c6429a84710e661f64459ce2f1d1221760b18a328fb31424399858d03ca2d743038603040a07dc0bd87190a6a3c0c42e81630fb1217630185090c0e08140fb817b1e0621743ecc7d91c95217632b86030c0e3c0c07b82812a851cce2c681e50c0e180c10281f716ba05ec38c85351e0632bc27484711cfa1f643ce47098c661a8237cc50908e216340f282050c06181c0fb86050c421c043fd87050e061c240bd87331e061c640b187430d26143c29a80f518321eaa349cf0b1d9e0e1c14783ca8a1311c43f781ff077a0f1434985090c421c043fd87050e061a24384873302c61d0c42e8f0b1d9e08dc1a282a91e221be400e88b3068521763038605195e143cab28eb28e67181c3028e628e1316340f28b5d06923c2a349c4710b1a0794384873310ba0d8c75686932872240a399c7790d321ccc7e447098a2216340f2870906c623c46708dcd1f923edc2458fe88e1314441e3858d03ca21740b1851916a637e470c8ce10c121de43848fb719c63f2242ec7791ce514263b486070c0a1a6448888cd0a22145c2958ce110ba398472d8e550a12122c00a94211cd921762c6885d03c9243e2c681e51d3a2d7471748cd88e2243c74c88cd0e6638ba487c769121d2446390847111e25564744890f8066195c395892510de242e140934092071f647bf48f18b1a07945a988f11efe39cc28a8b5d1fb123c65a9858d03ca149c28b8e4b16ba3db242ecb5d1b9a3eec7e9848b1f491f6614089508c4b07dc1028625022a05e46df84711d021f64019885d1e3a23c441a93210fae3cb407c8519023d1f5e2c681e50fce180c30387f51ca214d43eb48f1806616340f280fd1d06017403d865f1e5203b46fe92df182614d42ab8f2c90bb16340f286592b0e3cb47288caf1e7628cc77d46258c4a38fa3a1c03304ee39ba312c58d03ca2d7479684711d0208143f386030c0e07dc3fa81810c4a1c643be8db71e321d0c78e85150b1a079415382e317563cda3a1c58d03ca39346e68f251e6e122c79446258b1a07945ae8f2d08e23a0430186050a8a) (q (ReplayFast.packedGroup 6 0x18240778d3f16f615e476b40ef9eca01940778f5900d2222a077c4b71ebe276c7048f79094a381a06cc0d90d3e3d9426a80650fce026c3fa84651eb21df43b488f11efe1eac1de81ed1d7e23d446189170e56195c46d8e8881b3180c3048f65182615d4a7340d78c0e18243a940a186b23d0204bcf6500ca11947ac88d7013623c47bf87ab0c06181c05084b71ebe36e44ed8ee71ef208b4353864f01ae025c38c8b0f077a1cac0f6891d1d7e19c431640d7813623c47bf87e70fea3c743be876f15e9025e04d8f7f1eb223c405084b71ebe276c7bc864f1c12381c6dc8ee7012e1a9c11680650c06181c0ba8e4b006e035c6318d5c81af3d6446b809b1efe1eac2ab8445088e217c3ce40a18fce180c30387f50c1234cc69b85770aea2dd4ada8af4813716340f282050c0607dc30288d30136381c05080d702fa151474540d791a6019405081751c962d4c1b08e8902be16340f28e511eda03e4748884111ba11947ac8ed506963bfa050c8d30136381c7048f5f0b1a07947288f6d00ca180c30386090142119406b8f591eca155c25b87511a7d02863bc88d31e3a16340f286030c0e028438c85451c96059406bc8d30136381c7048f5f0b1a07947288f6d00ca181c30484651eb238dc7b240a18b1a079430186050e82052204dc0a10e82026c050858d03ca151472888d31eda01942328f590aae035c1ae8e4b016e180c30381f703fe075c7a081a716322fc42c08bec81af02842c681e51ca2234c7b6860900ca11947ac85570c0e180c04d8f650a8a392c78e8165171a13545bb409b8b1a079472888d31eda02842a28e4b01f200dc288809b086208140fb815f02fa047c1b088411d122374114882100b214442c681e51ca2234c7b6806508ca3d6476a80610ed502862c681e51ca2234c7b68065040a180c30387f50142392c2328f5901ae1c641ab8175113e0e5c44381ed118a204c75f40d791a616340f28e511eda01942328f590aae36dc7a087791e3a035c2c681e50c06181439e8dc481af16340f28db70ef21fbc30381ff01ae03645b483570e7a0f9c5c983f316bd036630186070afa347c1d5869f1879035e10286070fea34545c1835707420e5c66f40a191a616340f28e511eda0194303811516a611947ac855701421de43c28f1d02ca2e0a050c8d30c0e16340f28115016e081430181f703fe181438c80d701de02847bc40d791a62d4c2c681e51ca23db407c8115040a180c30381f70e3237fc0be82a506c23a2204dc099012e200a032c0d700ca03646e4406581ae026c1ce820503ee06042c681e50fce180c30387f5087601946f5877d0ede1c6407e8b5d02890196032804101ae026c0c582751b6a16340f28e511bba1454a8188b5117a23744258ed5164636ec1ab8dac8317035c032858d03ca08246d380d91b922de44a884ab031636b206cc58d03ca2d1406b809b073a08140fb81810fce180c30387f51bd61df406c87188413035c2c681e51c1237441048dc9193a37e406c8dea8413035c032858d03ca10ec5bc89511b5a12440c5c8f11bb2379207ec0d71bd6377448087030315035e04d839d01ae08140fb818100ca0a0c238858d03ca180c3038609041214440b38951062e3dfc2a180fd171a1ccc5bb431781360194141851112a216340f286572a2a1d0c005805d2a86164423085431c9d08263fa809b073a1f9c06b877d09e5035e2c681e51ca2026c032828300660c5c10485110a82254406b420981360e7410281f7030216340f286030c0e1fd4302820881af3db406b88ff1c950c5e04d839d040a07dc0c0858d03ca180c30387f50c0a0c5a06bc4092ad21642032c09b073a11c42c681e5040a180c30381f70fea18140c080651c5e035c18bc54504131c6442885ec81af11c40328e2f1b62026c1ce820503ee06042c681e50fce180c30387f50efa3ab438c8f030ff61dbc2a195591d1101962388db10b1a079408a806501ae394465787d91d59035e2388db10136059c0328b531d1200c408a8e9d07a203e4ac38907108218844538eda80cb11c46d880310136059c1ce820503ee06042c681e50c0e1f5c74e851916462104421882311ba20cc475840900ca229c7568541170502863df8eb681371894050809b1bd6035c3bc82050c06181c0fb94ff0e31026e06b84711b620814301860703ee026c6d6817b0a5600f438c8b0f0d322e1c10487050e0621a2104c4711b62195ca9e872b124a21bc18b9340813711c46d886570e42035c2c681e516ba3774381851701361cac492886f031611c46d8858d03ca37e46e68da7266637920c5c4711b62372402088d8813716340f28b5d1bba1c0c39084711b621fbc3f386030c0e1814587835b026617c43cc87c9013637346e440d788e236c42c681e50a22035c32b80d91b920104a8182a7116a22e443f8917028a2d746ee87032a6a0d6c1a48dc31b760fdc720414588e236c4288872101b2372402095031172245c45a887f117a363c6d6854f09d221a43828a3311b2017e02f8dfa81b311c46d886570a2216340f285430a6a36b46ee803d0e0603e406c84f10aae11846e540d98a2216340f286030c0a239c46e884b123a4cac2ca953481af14442c681e51bd615142a08dad1b9222742388db10b1a07946f58e511bba03e4a8182a7116a22f443f884b024216340f28e511bba) (ReplayFast.packedGroup 6 0xb541e884bf27be0bc403382bd03ca1d7c00982d328d6024a18fc1e10e524d2a179caa507fa2a6216ac65b05961ba498e86fd2be61a140fd860e854b0a940f091af212a090454794e3261e12348d642a583c246bc84a8461093e46aa10fc6fd0d3a082426441e185b20b5416081e123ee0b5c86f8a8f043e4a1c18f80a7090e2e14940421f8596029c17882f3054a541c2119287043e0c7e3ed9270843f029c243849b01964a0494781f70d724da49e392ed0b3e3bf410f85e107ce0c7c32e8ef4854b010c148806729ba024c11082a4843f111c8a941f7814e04740e2806f0315078654782cb043e1ac439986e903c224bc32d86fd0a3e4c740fd81f68a3f1bf432d892f0dd21ac41658679097e05140c880ca890b198cadf424d844222620f0ca8f0e661ba410f86b105ae0b54165824d2be64c74a6690a5055e07ec139865b0dfa18940a284bf0cea19dc0f084850d462a6c18c8c1e849b2a3c39986e9043e1ac416b82d508460b2c32d86fd0cf212fc103820921c2437436a879909d603cc3e5875f03da3fcc0198281049a146c28f90d507aa41fa399c7d5043d1bae3dc8206843f0b0416a821f151e504ca9991f10dd61ba479e8ac90dae121c8f746eb8cb60b5410f8a8f05821ccc37591ee8e671b5c3988f3c8dd72b2416082d50dd507de0a284bf0cea07dc36a47298cb610541204721890e463a38bc2ff0e171a74ac1424184820b0c16d908e8e0f05dc0b7820a8df346ac161918c8dd7121c9af91f08dbb010c9d446a3a1b2435c25b90da8c9b082c064463f8cb61b52312c2cb0d0e196c37e860f828a12fa304c5df0135181e082802a818b0b2c062860589a6211a301caad15520e8c55d45f18fc61fcc37f45ed99a22d643a445959a260e8466e45918f4a1e8c96b4019836e0bec00c95828b1b195c97d45898b12450429a91428b13150c29e925e8aef194c32b918089cf06640ca802a82e3012c0b581710416139c06381b900c515b630a861303e2547a2adc2470da905560aa81128a1307cca3944f3824e04dc19744e987765232273c2cb0416012c2c780c6897b0cbc17e44bb80de01ac04d447383f64dfc97686eb09a111c629c8b4288db19a4af24447a52214cc4a84445808e22c20f4c4d703d110c632a9432885714cc47c93a51ec10f4633c81ed0dfa157425f875f01410d5e074939e866302bc04d4327864e059c0b19116864f405c0b2900080bf017c383432180be1dca18fc05f0d450c5e02f864c85a7017c3bb42a580be12f213ac05f17c508b602f8c0a8453017c615400f80be003a092c05f0249086602f952e8417017c60a420980be57da103c05f2be1081602f92e2829f017c0a741ff80be3d3a0fbc05f1229079602f87168317017c2b6410b80be042a0a4c05f0ab5051602f949280c7017c031411d80be4cea081c05f128503f602f93da81f3017c27340f380be4cb2077c05f26b1036602f81028143017c3fe409b80be082a04bc8c91871019602f95f7238d017e02f8097093e026a02fc05f012e01940508bad1be1028602f809b012e3824482858d03ca181430185111d150196050806508ca16340f28e0901b203bc5ae80970082010c3fc89512a0622d443f80f31f1a09cc761823300ce07b406883790c7e03e478040f381b2025c0209503116a21fc411858d03ca38240778b5d01e63e9407e88131d8d03f62c681e516ba38247d2806500861fe4119806703da03441bc863f1e0a03e6082885481e7025c243809a81df025c02f890501350366032898701dd028604d80970c0a18240508e251382121c70640a1812e127404d405f81fa025c02f809b0142121c7db40a181b203e404b851d007e026c032858d03ca127424f84871f6238340508e0301de0684414950281b3017c04d80970b1a079424e848701fa03cc7288fa480bf026c04b80d9090e03f43ff80970caa00fc299843d1172245c45a887f117a1c1451980f71dbe32a420d805e81b3025c32a803f0a6610f445a88dd0e06561c06c873a81fb025c04d849f093a276c7048e2481e718143048fe913823eda077c09b012e121c24e86050c123a9c4e08e9281430a5ca1b409b8142026c2ab8fbb0142026c04b858d03ca39445ae8caf1f923c2472d8705146603662bc8ca8814301942328f888137025c04d80a11f3e276c7048fc50956384a068c0670522515a04dc7e70c06181c3fa86091a7e026c0688b770afa34cc3a0877d0d320f146a08c2d0642342a04dc6070c12019404d809115c630b418f8d0a814312ec05040d787fe4d72068c58d03ca081430181f70fea181406b40a1812e16340f282050c06181c0fb87f50c0a124c248846d014235cc0688b8b01af54b410385ec81a3181c30286031ade163410c869901a235c2050c6070c0a180c6b7806500ea163440580f315f1026e30186070c12035c69f4097812e119c032409780ca03bc043809711163d6204bc0fd01de057c06c809b11e23dfc3d587e70fea02842c488ef11d6212c48f87292b6a057c04b809b11e2163410286030c0e07dc3028d791b0a04ec2ab8e4b02fa0e7408e86dd1a5102860af8097013623c47bf80650ede3c740ba854f1c963d9427484b70f3a3d7c07b8db913b638247738f791c0e0b4c152800d01423a2207ec06501de024406c86030c122b9c618831f1a1d03be06c86030c0e)))) (q (q (ReplayFast.packedGroup 6 0x1fee35d874c8ff3010ca7c8320835f0044a7c84ba812f06bc04b46c18d820b6480a47f59c6207ccace863904090b1e0168aa71d520b1a3f7c1f309e64c220a5c6e905d2052c21187b78d92205c36587b70fcf1d3405047dd97c20c4c18a8ad881fb108c17b82f900d603f23ecc06b04d90bce00d82f28faf0d6c0b1855c860300fc18043db88260f6cadb47b985d2052c21180a105f61d34340826c8b931ba4174814b0846206c2e480a08f5742744a890e681fb03f413647a7878605e23cec6ad0f2b1e4425f42f380220bca3b0c7a90ec212fa394c7291a610b6e66782db1a511e3e33285508f0b1e5425f431788460c5c9c3477f82ce0594807477da77605947f54777856612fa3b9c04d2751147628e85332219042e08593ce8ea319d43a88b048ee34204846851b210d1dae3b182df29f51d8e9dd8ff08ea73e3c8b743dda102422c2489082837f0f740df84128ea3160418d474f8a5214ac29292b68e9b1d8c3af84be8e93220c468473b8dba0bda163d129058d1cce1b4855c8e63138439846b58d6a0282398c4e315d113ae2bd8ad2863722b418d84ea8abb4f1483b82df223d147e4bf82f689d70c7456c44c987ba02bc71a43d1841212fa184c73105f50b762ee87cc85b70ea45b6417983e60804279817885ab2f4c1fa8cf2832308840eb40f3993e0482016c0f3005a0bfa07fc1f3292100b607f80f3271201444c38661005a0b749d189490d321a149b1931d04020b540c8851f0a12250416d833727da13220c8c02d01e603fc16e894905aa4e24028931d03f607cc0eb801327460d843238191170a132216ec0f3270a03fa079c0f3005a03fc12283090d3e0c1c38b82cb05ba04ac321430981fe091401695470e2d08a613a82290da90b7616582fb0c8607cc96540f3805a03fc4c382950d3a1a3434f871701e60c1c17d80e505ee02ac0f980ff059609142d385b306120cd4312851e84d74c3c9b540f3809a4db2016c0ff049601e4330828b281619e406793a327060044009826b129213ac01680f30e9a4bc216dc2dd05b610943998ffd050a2c92079c66105961c84079875f0c9500b60d080ff051619e433080cf002209ac028802d0026502c1bc93832746261c125807906c20d1c35180f307a21d2416f915324e24a44215921081e70b2c39080f32846157471a44eb81fe1984145938309d64bc433c80cf002209ac9d1940b12921cec3a6d5d126921f8c56693c726d51cee07f828b129213ac33080cf00a200b4a05837927064e8c1b083470c8e06443a482df22a649c4948873b24211d2683f90d521c242dc39dd3370a664fe47b046478596205c2dc87c889d703fc14586790cc2033c008826b00a24e8ca058987049601e416589490df61bf430784eb06e24cc41038647270e11a2275c0ff0cc20a2c4a486fd019e004412580790d4603cc13a84eb0da90f4616e82db1ffa43b4888908b07a24302399c2dd05b6422c0b08ffc8e5333541d48b728e430b2c0fd81f30b8e075a37cc6672a351a8e340877e86130c242d9451f8a3e0b7416d90d2861338d40ca83088ceb19d418d95988ceb29dc18e8b6e8c4b17b418e8aca8c1f092c03c81e5072209d425f451fa18a0b7c91e44c99dc60b7c9e144478eca0574105859287a300d421543cd8e7a20543e4430985620c2218fc04d262d0c26165824711ed0bce00e861685871cc417b41e183f605160f981da81ff03fc54782c30dd23cf436b80ff151e0b0c3748f3d028a0bcc5c281e10c1e1892179c145151e0b0c16ad3630d620b520a2c2c301fe2a3c0a2804f05531ba44cf424184820c6418a8c231842309a120cadd04260c4c5124145828a07841208446854b072c0e0809a848309041618a8f0dd2051437f88170d3a19e407f8f3d054a078416e901d239a03c4064801105e60c4c1428adf23520fdc15492e5159d090606580fe83230904189831507a1051607f8a8f0586078432d86790dfa032c0a280e905e254cc56486f903c20c7c1e641458dd20b2ca11864b125e06440a242c381fe2a3c16194890dae03fc54782c329120a940f08309019603240d0804b099219d480c918504f6147a33ac0ff151e0b0ca448309170a078416e8625a37e472424391cc8c1f0b748d584912359147e80c91b32356194428f459f851e500228fc52902c6379c0cb88bd001623ea264c1e1223e0b7488c41f7814e07dca3442c381fe2a3c161804f01923cf4183869f26690b0e07f80cb06120784547842309920b0c16e91cd232a46fc05382f103ee447c243849b2392474c35c93691eb617848e8851d15a5132618481e1088f46bc8d9849d23550f46543840115bd0c263ea8ac9151e03fc18494132a66078479e86d70df20f4418fc2c30e410a9607f8a8f054a03fc547831f29124e821e8d533079b121c8d6431f85224cd2152c6e91e7a4e82120d34707f60ff45d440ff83c20a9416d934b0cb609043588a8f08460b2c18f909708c24264a2586e90dfa1a7434284bf040e08240f290a3213e42442ab851701fe3b543f888e706f22224afc89e1079a38d218fc1e1054a0b6c9a5865b04821ac4547842305960f447f68035063e1ba437e8685097e1c04103820903ca428c84f90910caa146c07f8f61116a22e443f891713c20fdc39643d183c24d2c32d82410d622a3c21182cb063e1ba437e869d0d0a) (ReplayFast.packedGroup 6 0x2cd22e5c5cb168118be5a083f31661177e095813d0055169e40688071935168694390db095649aa2b7c7eb100515767a98b3889d713ac2ae8c930ae232122aec55d0ade3222275cc8309d631fa2bac137024e00aa1d6c49d094a43521cfd58b18ea0e7c62f43ab875a31d41d58b3e875b0eb41d88b32866f177c19b455d8af613ae2ba8c7c89b71d5448644b3a5524edc875448183f202d426d446b9b9a1f2a20fc4a30912126c87243fd88260cccadb43f7a3d2496424f90d087eb41448229005273240c2038c07102a6117a1f5c41306660faa1f7cbc90b420b3c170919487bf441c8e682e1250d0cde27384128653427417190da864f18bc31d874a863747ec1649286862f479c8f043158652416a189d19105a246ba128d1df0922479206cc4d3005603640be41bf837e09445e183f717ad0c1602e805b23b90b7e240936a85b310843b2875b05af1adc05042c7aa1a3b82161c2c327850ae61f382b88587126497440cf88fa033c23f42b985720adc067c6310026033a160c4b30a9d09461f783fd179909363c08b1e837f0fec20083f519ed06be40b87c881df1b2436582490fcd031611883c3048a169a016c0c5129206bc062802d0e2e0a4432d80ef058500b634f871701de00b418387a705f100b634f8307049a031401683050cea03bc17c82f701c20a3c12e862521523aa40df424d851603bc120c69f060e052e17b871681df06bc3ea80c5835e1bec37e865b059600b438b80c50d3a1a141ad80ef28464d8c0fd820101ca4d4c0a5860f072e1fac1f585c7082503be34e869901de56840d786fb0dfa1c5c21182cb0cb61a1435884bf005a079410f95f929ae1ea4120421f8e9a51aa077c69d018a1c5c0d786fb01de0bcc9fe40ef8d3a0c4c01682cb035e1c5c0778699063603142348dcd2c1e0942077c65b0d0a1ac425f869d08461bec37e80ef00e60bc410f87b907be5322077c4230a3e4c743ce87a9062d031638b80ef0d3a0314a11936301ca4d4c1dd821984022c72062c71701de00b40d784c905821bf421186fb0596196c34286b1097e08240f281bb0226086434e8359018a09341dd82df058d0866211808d02ee0cbc10c424d8d0a1a7421186fb0dfa196c2348057065e190c12680730d460b5a160c1af0dfa1c5c21186fb0596196c34286b1097e081c0f2869d01de0dcc6b493890a121bb40089353263903be38b80c5035e00b407784670d3a1a6418993a305820b641e5814b0f1d0b7e206878e81df1a7418980ef05b31c5ca1181f30d3a1a6418d861b04a316043ee40ef84a206bc37e871708461bec165865b0d0a1ac425f820703ca1a6434e82d905e6024c0098e3501de1d341e5837285b3094416581af0cb61a1435884bf0d3a0c4c34c87170846031437d86fd08d20b040dd83cb066e0e3410f82d781de5322160c32705ae1df43b14251835e196c016869d2712004c71a840d0aa1093634286fb0cb6192c10f931c818b06bc37d802d0d3a0bfc79e824d27421bec79e8ea9018a06ecabb817a849b00b434e8313284e583c3ee86990b020c6a0dfd02705820c9a0d7c1af04a225220ddc20126220bea0d7c699062a094417f842305be06fc165802d035e2a9cad0824105b20bc420f84eb08d6130c0dd824c89d70944258d34905fd11ae3f18817293a0f6c97a42d982a61ba498e81f301c20b641ad817a85b3119404682d91b1106be18a825105fe108c0df802d08d655dc0d783bb26a511ae3748f3d1d524c749b181f304021b740bd4319815e52aa18ac2df005a09440df82ff062a323c18d83190ede12c4ad08241083e0da40bf441f88ca3d4c0f6431b97b22b7218cc251037e0bfc165931d03e6080407080e5030205f4232863d194a568412043158dd23cf475480c5818a010c0bf42df837e00b41ac831a85b31f8c37f42c7857a57cc33c95f8837f094499a8699058e107c12893350dd20c4c0df802d05b2323c1e5835b0aba058c98c84650dfe3d4c40f824085b30b1c20f8251266a1ba418981bf1282059c0b2813926324ff42ae42c784a20c4c16f81bf837e09440d941bf85b20c1c1289385005a0bfc99a83130796108c79e8139062a0c6435182c7084611ac17880a108ba205c65e81bf04310c661289335005a0bfc16c834507964c7448681f30c36090216cc30704a24e14016841f08463cf4754831505b20c4a18ac9090ff10c4e1898319062a2c92189ca77062629ba20fc25105fd0b1e3608163058d094634f84eb0786094434e84eb160a00b418d8c8f0ede12c41b482ee8637261c20f4251863613ac11283070e160b2c0168f3d1d52094410084d305f6022c147817e89d713ac34e802d0cea0b7c3998c8f05321f5c98c47338cea2c14016876f02ca1ccc25842df805a0d644c382de89d700b4183870b1e7a3aa418d869d09d61cec3a8828f05f607cc01694270c291d4616c867489d70a2c02684ea8e770a4439d44eba7520bda18dc75101221d4434e831b160a1a74a1584ea8ea31a743a842df86ca0b7c3b54205840a0a6a402c0af05791dfe9dc85f2812f05fc09d809685bf1df416f877e8f0b0fac3c887848f2b1d3c8bf42058cf2081220fc36502fd0b6619382d90efe53ea07cce2b01f103be20f80a101de1e52101c7f7040615aa401c6bb0c4d2006097802a8fff1e441f547fb8fd61fea3fec48721f9)) (q (ReplayFast.packedGroup 6 0x99e3478685046a1ac437e86fb097e0824385415382a617c42b592f50ea507f60f993e0830306cc99a8181019a07f4039817f04ce11a409d8e2084cf060406681fd00e6006c008823302fe00b42f88d89055107de09b855c83034cd40fe945726a6033433c892b030207cc119817f0d1e1ba417c826703ee014c2f8855c84cf1ba433c82330dfa192c307875f28d507de06693ad03fa19e4495818103e605fca2b86e905f207dc3479353044208ccae88267067e4daa133c5f1035e0f6a0fec0cd02fe07f41d341e985660bf2066c2cb266a033401686990d0a2ce44e88c090a1a07a41d393a3286e4f340fe80130a02152a0f4c65b04ce0f4413440cd836600b459c83a50c7613f4066866128021a849f882010c6903361d28503005a30244e88b39074e137433c940104ce09a432e84f703d23d4c9a9954b0022006c2b587e30fd61fcc07e82bd187604fc29c8863019a25120f4c1e31672114c25c81e920c60a143ee43a5805a302459c8685074a4e8c23083a71ea61b021d2c3a508d10e9e39d873320250e960168c0913a22ce41d29385074d1a0689293d4888f1a0455b43a7875657121d2c45308b6143401683a504d24d4c1d595c50f4e111ca13853706ed0e969f3873b29ee0e941d38b3e90ab07fc25f44dd8cbe5002074c6f301d20bf2227c54f0aa6157c60843b18cf2113a1d3c3b1074e2d5c53a84dd16a10f4637482cb0dfa21541e84447859604fc0a08227088d215637486fd0d5a1ac413a876501f9067e00d801d033e017a428c00100f520a601a807a90031974350479d83f60bf2084c10906851e3e0a088008d032aec2c08a7084d34c9c97a85650ace1a04aa5426788f6099ca89826902b657fa1fbc78f07ee49023cac21b09951d3e24f92708e37215467a83f91a61192605e8b1687ff1e543a743df87fe1e7468d83f919dd09be4a5826f07bd107e2728d2687ff1e741ff83f119f50f7e32492b5094a43aa18bc317083e1c6c414432989ae33c2172c3df06520b9417391ae87df34441f746b5a0fe12348a540238d6a008c22a885090ab2f2c5ea481b865a133a38dc4a923e507360fc871a838707340e1809a8c6b1e4418545ab8c6a16aa3fdc7f30ff50e96a4b83a518bd043601f94308213042408642d5976e0b54ad44753a66a4c7417f4131a4a604c440d848f21950f761ee8753093212ac8ac48518d6a11f241dcf5b0c8220ea3c9c54f0aa61e4c2cc8dc0908f28f42a946b58d661ad23feccbf0ff920a687384972539209e0828d8a9043105427a481ba4a6431a406c5e72645202e40a87ca8407080c3aa47e788421f9a401d4e304d51fe65c2870885db0bb43fc823a8297052c99a47fd91fa02823fcc039007a42023fac5111c8d1f3659e8c870ae63202384c32d04c6383a31dc63b0e111e765e28be907e62f3a3c8d5c705f51e3640c87bf0c251dde2a9854f0bb2143a3b5c02d16711c6e0f881d683ef38c40fb464b8596192a19ec2cb06790496110812485e30bc43fa442b807e10aa321c71b0c8518ce29995e28657190419544f5859613d2286c78d0f390f963c883e489d30544274408f8b3214d43188483004218cc2864089811e0224165802a8b3b1b2c3648593859612fa087c10f0b390a8e4e7859282ab0b2c151414b8ed6055434286990df6196c37e82cb079610840d786d50d6209d41c6814a8ed711749d0846708ca055422e86990a960dfc1ab87168a97168c01683aa89632fe45f6857916350ff6a75876b17c905561fe815488bb004c9cd43fd902e12c2154c13b09d5055617f815508ba0234154415585fe0ff401684650be21174a4e808d2b42119c34286992ba20b2c9a483570eee508c9b181fb01c2152c0f683e90f9a05d41c3819102aa4dac51b847f28f213aa3e6c219020a51aa3bbc46506ae119c135455d8ffa1bb43bb43fd85fe11942f8845d08ce0d5c1fe826b0ff24d8a1fec0870d0a0b2c3e681ed1256003c1fe445d88ba010c758809287570eac590445d85fe261c4018aa708ca1a642f895d108ba4d8c2ae81ec9007119c232880305764daa401c35704d51ea63d4849d171d1ea692a848724b51e5629087948e9f1d3c54647a78f521e9a3fec3bb0b250b4e05582d28f2b149c3ca47f9877607b23e6d31d0d8f13cc10c44b3a0ce0a048e5441f862e4b0c882849325510c5e20f84b2862b2204363425184a21f3418b827b06290946831906904f609423eed041050246923d4c7a90936128492347d7aa0e1f34935849124f91f365cc848b050209cc81147afa34a2f7c92045bd939e16f23d4d25b2482129c92c478f87ee1e3c25190c685b733ac16d47a7a4ca491424e9258821b043404d479d80f209ec6de478d84f201e23bec78d0ef91e3e1fb92448f1b2f1c1ff83f118391df65d48ba5174d1dae2e985d71ad50f9619d83e48ec713042b4470b8e164ed23b0c75b1fee12447fe475b8956124c83242c18582154a259c4b3276e1ff22a4c6cb102e152412487a88eab1d8405047518f5e322a0d7c421102e03bc37f419d902e10343c681af0f9a0d2c3a3891b033a17ba33ac699079518be5998b3b0c5e19d239dc733202e09ec8c1473384e60a0413f901e8e171fac3b040b1816211fa0dbc02d036d0cfe9e3833f27d91b06aa585f10ad519d62e5867526b9188e1f886228d471fb43e6467589aa) (q (ReplayFast.packedGroup 6 0x6cc0774177a8461f6417b40fd82de154a077d33504ea1b2c364881705961a1437d85b90b3a03bc1c6817508ca052c10195a102ee0ec420680fd05fd0ec66b48eb9005a0cac275438d88d21bec13a86850b3a0b2c40b86cb0d9203bc97a847305fd0c2627184b082eb05d40a542d380420b4c25e427584ea18fc35893630e2d09d637e86fb0c7e092c03c86b104ea0e341d8416f8f8a0b3a0a7c02d09d502560bb80b7012a05ba07ec42301fa147c264814e803b004400e83088ba329b458a45bfa90a2d9a2b1c05d16e113fe2fd85ff0c0234fa126c24d0ac511ee83580eb221105ce27f8bf717f616fc5f9416d82e6012c0b6813308f517162e28af109b234da2e2c4d509c62b82126c60f043d01de126807715090e961d2874c8acf28841bb42e185c2159a2ddc837001601fa2cac5c50b7617446c340ef884203ba1cbc3970b291c6e28c87d287bf36cc1ef44ff8b9a13fa168c2cb0f210036168800c83d303840f442f183f60bc2312c3b90e35181e11b86068adf1fcc2b740ef902e03ba307c2370c1d079e32a81e68b8715a438c450d992a322c2e18bb284ab09544e844c18cb6120e34684be88af31dc55e8c98875f1ffc42d4397875e3322184c4570fb90b860fc820109810b6e17d851f03f64f42167c2cf266a1e0c16583c3012205fc09b81270cb610541329582859f4cd4184848306a60d7c45682db1c4200b406594350d5e0b3c44142db8612120c45680cb0cce0d4c20a94350d5e0d7c12295510f061b4c16587f9025e1ffc20f82db0a1a222c065862505c10b6eaa882cb0da61fe43c186af061204bc3ff841f01961054a1c80df072e0b6c462488b8a1a220e28585a28a1b14341458392890700b436984831d7a13864458882890722c406583090da60b2c27080df116619940298e210a7a1b4420a86af005a120c59c48c5a19a494424b92589167138445887af81961eae9af831689c322241848dcd116214440a0812f0a7200b4065827109c21eac59c8501264e2cbc3d781b72b060a3c32148b1861222b609f86d3114f17a444442cf8cce0b3cac143978a1a0e5a44fc0bd1561222e582888b0afe227659983251679222e55d857f14e10c2618493349107220c558430986120a3c3ea8880911300b44e8481b9cba032c9e4834281d3206c074488398da0c946404881836e0bdcac14877956e21a6648832518e10c261bb83091ad2025a431c16502ce4022184c3770cce10543c1828b09ea560a170d2512482124c86642cf84ba0e4c100830884ab0b3c170825490bf2bfc15d416f82de023432644e190be13842718ab890bf2adc2728c908b7b09749f342e185c20b2485742cfa13a464416791ae84cb0cbcae382f8827304e413287f30b791ca604686ef810e00aa2e0cbf90b8236121d3d401074d16d62e685b517e90b6e16d8acb0752138c37785cd22091bbe56580bd075113fe2eb872889071d8c60d856888ab115437784ca8227008408984ff0905039e267951301cd1ffe071821b260515b62b684e509b235522b6cb0d09ae2baa2b2c3510a6a15b21a8c3510ac91fe640c82491d8103fe30980ff0c291fde27a82f503f61ffa399c3c50e651f7607184d08f732b445a487628f53178c35243df859636a40b4434189ea0d043b8426784ce0f7a3d3c61d29a620c2194c32915e6136469c479d8c4e5272394c5c11b0d19f613d8273203511ce21182090cfa06ec394414589a211cc0a24781a0ba03ac8774771865e0bd2398cb4b158615c4560467da70e0bea266c9d32625039e26684cb01ce19f220fc731083d1d7e0fd81f303ad1bc619782f886ff02b41bf441f883e2b9c26b8ae881c7038c37841358fca04d2195c3490655037e3f180de8e531ca42b4417b837a05ea0e3d2290926430a0dec1c7037a026a260c0b50981099e126857f04cd1d369358bdf235d1cee8d782a724d516a63a688f28327064c2d443e385960f941f195c70f391cce1e3814a8e531fac3f987f70ea91c6e1dd814a8c2318442f783168e17032c09e81c50c9914763b8851d231243ba372cab7017a2eca360c2490f91055640b81550dfd0b7640b82dc8c6b31341d18c488ac71d34a2e455d98b6320c1d18c6c866302ac19842dd85960b7200cc02d0031152e2ee934286fb29c41be8aac890302cc3fc42d7aa7e0b5c77843a996222ef458a83a917a90e561ca83930e9a080435784808a1b0804240440188020fec3944501975e02f455644fd8d3a025a227c54f0ac2113a26ec3432a0a2bb223dc20b018d08b6220801504590fc6ae29381067d0f6e1b7954906ed0f463748642874b1b945028a9e873f12b4866433f8f52491cadd9240849b1e041268b7307e22d92133cbcb0e3508a63df86d283eb01449e6409784ce0cfc3328097266a207c37d861b2c1e1a140f981f504521fac38b864b0c8239ec3dc8ebd1ba50cfe04b93350c3607d4133865b012e207c37d861b2c1e1a1423481f304521c5c3a9864b0ebe4bd217ec39f18010af624c9250855341040b1913e84cf025c99a881f046b06dc37f41f7818202fc54541819702032a085c5630215033640c86d2812f4cd434c9335012e03340fe8153a8460bfa04bd33502a6025a08ec2350096029ca9f84d30239025e0c080970199054e3478685046a03340bf81fd26ee07d4133815327ce11ec3b2826503ed) (ReplayFast.packedGroup 6 0x2dc0b28b2c816f011c8619437015e024481d40af808e430c0578ea30da502be02390c3015e4874a1b94b32b8211d422e920702c2509c9198ea301962c1c01683b0815f011c861942724660134aae848f2451011e01680b7008e117490380af2426109455680eb20760a240ca9582815f011c0db80af08ba481c1b28475130e40ec1368509018b0be4ac140b7a66a011e05780b70cce117411880c50632011c6b4828907290c660db80c5015e199c22e920704623c4c81d80eb155a1094909836508ea1edc136821f09d24fa435683ea84db03acaaf40c5863202bc062869b05fd03160db845d240e0bdc17c940d0cf207cc070806b207609b406280eb06f90c6605791ed08ba481c17e860301d640ec14491d705d6065431a84b0815f117490386b1005a0c642ad84c5098202ac057802108ba481c0168319048a246ca4084af07a21a6c144860301d640ea262c6b108ba481c016943506311306a6f845d240e00b418c828b03290c66358866704624f340fa801306e2537c71a94d70632246c36785c905fa087c1d5445d861248d4aaa844f8236430a222c59906590c060b1830088431c1c22e441388ce48721fdc46701dd0f8e40b933487c318e4358817687b74bbc1e7887d1146101a1e6c2cb102a1a2c34a86c0828b05149ba43af8fc6203a1d6c7bb0f661cf40ff86a083bb0b2c0ee83cc840f1eec3d9820710a90cae02d82770655076677881d8868357ec270915f092a456219cc7c70f121e1c2d241d986320762092c3db06de0ce41f084f88217042c04d4093808a0494049416b8bae173464a412582d6049219dc8170cba1ec436486fb0dd6215216dc3ad075d0b0634d9582832b199c0ca879b0a3d06563338195008e0b041ac834d081a13f437c87f68583065402880470cce0b2c18484fd05820f8c1b8951b0e6e571c16d42c1832a011c18484fd00a2199c1608355067613d4a8d83e110160b3a160c2c106762082160c3e306e21efca8d41958cce0d0435881950dd21b420cac66706821ac49e68643032a0b0448d855a87df01349d4804d0cce39743cd86f087cb111404b40f38e0a03dc07943878d3e0e1a1d7c4530e3e528426842d985b22ed45d7832515050b6634e82d8875b114c3f284cc874b1a7c04b43878296025a156c6a705590d5e32b823d10d6245c39595310e0648aa1a2c7e50d4505b60b69536851b0a340ba43378bb213dc36686190fd6565a195c03314e50c2614a93a301dd0b660168c2f17450b4ea5980ee858714d422042c180420ce471a42b9a75e31ca150c5b50b81094650e8c76844f211c19641fb8252058c1ee41e99fde046c81c41c38abe19fc38a8766833f1f943f687c8833b144c29192d082fb19f4ae1414d829a2d320acc8190f91043ea90810f194904a63b084c081d317bc308826e81cf57141bf85a281bb08cc039802a80e34c2c03840cf905200d47d340b585863b8a04ac6551bd901de269812902f901c61f284be80cb2ec4286405780ae0eec09d806501de0f0c9c785e100e2261c04a808d08ca07b438b84230dd20b4c1ab815880e31a142348f2b25ea01c4074871680cb03bc02b813b271e56840328817046901960658a4926d5015e28882cb0d3a1a64347814b079611a42108065027e53a42a9854f0bd617843b5815d2b4628a457e850500ae0d640e1405781de1a740a5846908b61a641e58cb703420e7403b8347070e0ccc02b9381005a02d43eb83a4816b094460140578596015c01581e90e2d01de26d8375128e4e1406780dc80cb01dc1ad834506b21a6434e83cb0842052c234868f0d0a0b2c065805700ca1d9426d845b14522bf4081802b08260cdc159878480cb01dc1ad854f0aa60d1407786990d3a0f2c210814b08d21a3c34282cb03f6211c19680651d7a186c20981ef0f0901961138a49102e06740cf885b127a13140324077816a03bc34c869d0796032c03b93270a7209ba03bc0cb016a0d2407380ef0d3a052c34786850d32144416581fb05423af4b07861b0bb207bc196878507de18dc27d936500ee1cea150c0cb16721d24172830909c60e6c1fd900c83f7032c077936a816b039c34c869d0796052c34786850a9e55fc1ba832b104e0e241998b370842040c165868f0a0a154c23486850d3a032c02b81fb296a116c22782a10056207c0f781f303d2008c16c80b483f7153c2878777108e0eba073c35f01de1a749c48013068e4e1434c83cb029611a434782cb01ce52d465b815988fe4daa073d389002a004c008885b0f260b04073962f099e05640fd82b887370eb42e541c3868a509c0e184db00ae57f206ec02d0c5e0f7406e8163098210ac26441598ff60e6c10081592c5e216a1d7c54f0aa60b2c113877f146e113c0cf83ae842703c410944fb89f612741d684a500ee3fd227dc5cb00ee3ff424f84fa8b971d3c86f407780ee1df227dd05b20664114006902a858b416c162905289c3129c248916c89931d6c7f744c1a0b6414c24c8ff4897b008427d8762896300b462a416f8f7e05ba239c0cb039619321c6c1b70fd2560a050c1b72b06108c05040fd88a61e52077c2cb01de0e3407e84730e6e1304355835d0696560c14782da81fb03f407783c3071a0f1401684e081fb03bc239838d078a0b3c1ad80fc88e70e3436943b18b962cea1c6c69d01dd080e0168c4e81df))))) (q (q (q (ReplayFast.packedGroup 6 0x120409686f3003a538c0f5828701ba0e2c089411b868e046a18dd55506c20d7c03e83470e0a0c6a1d3d55506be0e9c245849921090e9e1af9555210612948b4437d8fea003218dc11b20f50c5632783150e590b76aaa82dc85270a4c0a542dd86b20d7c16e873f22910b761ac835f095641fa163d00f207241d4215905a85830c6c8e6420785ba1a4410382c6805f00bc08c884310660b0404040938c9e024c430408f811e14d42208013002a20ea121c65311ce2374437891d06fa090a1cdc0a726890e5601e858d2a8616ec436437d8d8a54d219dc0f70e0a328a190c5eb0bc61c72049c86b122e21b401e870310f6024a01ac03508110c660cb870a85bb003c16e418b832e062a152c81905490c3e1b083e485d709c41d34027804e1ee2132c2cb04c90b1e16586c0819f14a4328954d019d0a963c58ca6851b003c37f420f8d2e120a106c20d041e084453b42138cca1db2096d4cd0d06538a064c295025901f6064918100fa0a948b140c9a2ea01f48b18213093e121c24d86d3211a45c48bf87a9019501f618782eb058e0a34808846122ce01748ba821301e21cfc8908033019201f430e88311046113425b935f22e10c3e17582c708c2459c8ba828d2022084c8c080f10dee0c3c890829515410c3e02e857701910bae8ba828d202203c4016914702ce05fc53842c7851a4044160828122410b0613893a2842745d4109908d001e12948c04213805a0a34808821322e245d407882c122ce1b9c25b8aae858311840079181042645c424891628427084c89082bd809a5572109c00f051a40441658281057a458c02782c122e202a47b4865f08c21a6434e844122ea17c46c494e904250b060079181091645d215ec00f23020a9624e9174851b119c8b19175093e121c846917100f3010caae406b849601e46d9806b00de0a92144c0cb03720a240cb835f038a04cc14681d1027e00b4160830f2b050a260cb835f03720714099828d06a60d94165828b05110a361908096851304ac0e281b9032e012c2e3828903161dc2144c4bb12da0f5c32142778ade12f213ac1d10f9d09b6a09809126ee216a0cbc1970846560a126c299029508fe2f48750834705fc36e81a283af3bc440281d683b70884165819125961ca49d8418d84420b2c0ed81df276202940c680430ddd00960129334847708ec55b84d5155d08ee26c84e318f1087e16581490b6d04c62858130835f1abc32240e9858e496c15e90cc81cf0e6c2d040938e063a6a03bc2010e161934021945e801f1a74007809304e9003e07380930d0a1bf437d865b0596025c233814b010e0234ad0824d02a20bfc32086af0d621ab4132800f0c9603846568da903e601dc07440e781261bec32d86d507c20bfa049c6850d321bec16581af0126071c10f4093805a1a64165809708ce11940a581ed010e1d4c17f82fd0432024ca718eed01cd087e37d81970d0a0b2c2a4802d0d322ce407784670df6065c37e86850b3a079416581af067616e417f81772bf238d448d840d08d64ec20e3d5a10795065e34e842305fd05c6299843082db00b41408cec825b19e43308f11280102be32b803305064d02023c04702da488a023c0af23ae065c81d805b008e468c13b8033025a48bc0b8921d0cbe071c03e88311066208c4338e3b102648a4918853d1c42507491a8d932185071e0cb903b01e248ba0b6c12d08c205b490e4197882605c6096816da45e126c243849f246648a450490c2825b44d40b6812d2076119c294921c825b05b4288913502e248a4096921d0cbe110400980150a4a1464919883b246104b689a922f025a14bc919849d093e166491a86a5218505c69178171090e48720b8c0af23ae016c02391a304ee44d49178461244638ec47d88c682db02bc8eb8047234600b4139816d17be48720b6c461008e468c91780af23ae488c030802d04e62f7c90e8467207603c45b840c9805a03c467640af805a011c8d180af218600e40b6903b05020324436823a819302bc861816d207603ac02391a3050220dc06481712445032606484612439032605780c9218505c602e960882db119c90e8291029607b405790c3046612ac91a81c70cb60fec357821e8193127c91740af805a08cc02391a31e2602bc81d829108ce019c0a58043243a057c32c80c904fe481c1468421226a00ac29480f5032e0684a6e40c9808e468c7898bdf0a5205c489a40af815e05b4911805d008e468c1408033005a032490e922f01e233b403e861d1062208c36c844d096e48a2064c04723460a04016823f10da22ec06580c9039e44d20b6c0af08c248bc90e849b284e48ca057c047015e0dd2064c047234619646f340af9e2602bc81d829102e2052a057c0af246a032490e922f0096126c2439233105648a2064c04723460a04019802d0e6a48bc230923101e2488c2ab805d19da1e9c03e40af815e487432f9439245e128491940af808e02bc81d828d06dd02be016804723463c4c140821d094e48c41b7816d2465011e0239235015e113a05bc02d08ad02be22e80b706e201340239235284e02bc06440b7809a011c91a80c9182e02be0549233092a48a2023c45d008e430c02680af06e25574914826d016e4872136ce57296502de2478c17246502be02390c3286e11749038475015e40ec14483ef23ae00b4a7091ed05d6) (ReplayFast.packedGroup 6 0xc184800d06b20d84aaa90ed01d6015c323852b15ed020601b8009001a01ac00180310a6619541154061801a01ac00180090c9e00dc3d080da80b300dc0358309079e1dcc8fc402f81d600ba004c00d0006016401b806b130e0d8414a873f02c603dc9c2802d006243bc3c081a702322114421883d1066030c004807a80b30c241b0843b2aaa18da01bc00d0006058c1ac830906c200dc948805924e61944006806b01ee0d7c5808c1880b31184723851106b20d8401b800d000600c403580f724f601740b1811f108620cc03d80f1251100de1ac8061001a01ac001803710ba00c407b836106be027414a80cf10fe4cdc5ad8031108620cc0758379010201ec127805926a6476a030c037001a000c035830906b20a5406e864f08c2391c288803101ee058c5ad809506762104076879f11ba49dc030928481bb4a1c0b180ed012900de001806b061200341ac803701ba0a54943816301e2025206ec359061200dc938800300d6217400640cf90822c0408f409d8006058c006403786b200dc0d0800d000601ac0b18a330e7e032c86a4095806203dc72384610a22047c04a8843110e20cc99b807b06f201649a98304806f1cfc01b406196563b549414037852a00dc1ac938521a900de327800d0602000e0358987061200341ac8361000641d48278061006e40b41e7938d110e239445d817120b6391c595851120da3b542309060806f0d6418489870006413c006834706c20d7c01b81a1034e0c7c7fe406186b20c244c38003209e0d84006834706be41c40d580378e7e0b1a001c06b130e00341ac834706c20d7c00190510c9e01847238511019e41343cf80370ee640a4353809d0dee412201bcff3035a00dc07940cf930e0d6400180cf0ee63fcc2529048819f000c1ac898700c22cac8258e470a2219b41b090510c9e01ac1a38231052a11848238ed510b2155c46e90210fe2247433c83792a624f2c3b494010b2e05da030c361130e0d64001905100d600341a3835f208a0fd40b88a330ed222d40af887f266e0de414a83ca800701ac4c38309001a033c00187050c9e1e840309555021a3fd40d382e701ba0f6c298902b20b21114094410d8f42193c7238b2b0a2203747fd84a11ff1018601f853300c1000e067800d00d603dc4c383610226043408d8e4716561dcc2889073205e00b40d587a5080e2284452887910920ab400181208237417424e906a82273ffc0898b2b09564172089cfff095a41ca086c06b130e0d841e78773205d037601b81a701e5033e1b08987068e061c006835f052a1cfc80380dd0f42033a06ec00d00d603dc4c3836120ba194408681a72aaa3ffa067c64f0e5a248c45d817120ae0afc9c28ff480d7261c1848347052a01ac9c281e880d71cfc03540958062212441b885080d701ac1a380952aaa0c42035c00d00620d1c1b08047012a193c3308295130e0c241ac843b0a6610f445c88ed019e01ac06e867702c60c042c3858503421da430586a10c8e015c1fe85f7241d037621d846880d700341a38361008e0254018864f093a0c041a38361008e003429980950c9e10f4aaa806a819f0d1c1b08047001a14cc01880950c9e10f445e884b06b2058c1808b5b2b0e03d406e80cf2aaa42da067c00d012a058c07580ce81bb15541a38361008e0034299809508760c241af87a1034e01843809555217e143c9e7884726d502561848347012a1cfc90d4095868e0d840238655001a261c184834720720a541ac8301270a025206dc52b02c600c419d40c9850e4bd2035c8b9122e22f442588b510fe069c88490bd0a6601aa04ed04d20621e7c382802d0629025690881a7218101ae32a80f70e0a036a030c0951ec1015635a914c803b0a54330800f00390036184835f001a01548b2846122c245ccaaa849f21150156006835f068e44cc1b0807d00aa45e428b855710b21fc4891837928150156221836106b201843238699001a0d7c8a9829500fa01548b0805708d218940e39173090e126c8b7953922f90156330805508ce403c8b982c322fa583c3d1860d01e22c2a030c36106be01f4006834722661c141ac9153052a01843b483bd078e07740a5900f01ba4584230916522e61a243bd87751cd2198414a809d224603249a994e300361ff48b7848d0912422c035917c81bb2a24aac409d8886403c2348e470a2221648bc8b2b22fa57843d1860d04f6311a030c35f001a0d1c8998661052a0d84a0085030d42448c33b916500c2403c233916122e62a2442c9179093e121c24d908b22de0f4c8be4061801a0d7c14a86612802448c35086770cde140c3398361068e44cc1ac916522a601848b080551c8e45cc288885922f22cac8be84a30912422c8b780a9028a031a030c061085a01f4382822f0caa2a249828859116a22e48bc88230c5a245c226846f0e5a12d48b787a308fa16648be401daaa21a82006c01d09560d7c1a3955520f600741b0807d05ba027483c8527001902761af83472aaa41ec00e843b06360e9c1b0807d05ba1e84196809d0a3a14b42cc9088813b162c03e864f0e5a247446e809d210e16642539088803b03741af955521020d8403e82dd068e41ec1be9079003a0e9a06ec35f02360374252915a81bb0d841af807d05ba0df41d384a5224e007635c8e4700aa0d641a3835f046202cc987832d0e12)) (q (ReplayFast.packedGroup 6 0x14542c285fd0bfe23a447688dd1172224c27640298076105a005c363083900160058443002a0014202800f08d2010c36993a903790016002800b087212441e08079002900160058005003a10e41d984370ca2124438881970782208c45a8de7094e020c12b843480170054027801d000a11b41d94005800a00a42888519013e002a014c0050872027c041802908ce10da04fc00500c5002e00a801d1d5e3922002c6010bfa17fc28a809f09de13b4002800a813f18042ff88df1182209445c844908961874769400b80161884467844a81270cdc3f18092802b103c00a801d09561014331809f0f7e124c3b683c0813f005421d81c681271f8407b4049817e0b6200ac063081e10e40418093002a103c21a81a9003a18042fe8049013e066c5ed409f881e10d40d4801d0bfa17fc16d819b17d501260d4801d0cd218042fe85ff0bf62f744d38bf317da125c256845307821014357862729762c6c04f804902c610da04fc62b0881005600e85410cd2020c300875d002a005c024843702c658541d98711011e2dac35f83c101fa027c263956b1a6a192453c409f803a17dc3df84990809024e00e8669010618042fd80930a821d7400a8017009210dc0b1961507661c440478b6b0d7e37a407e84c316f5024e207843503be104424b84ad0782084c2024063803a238c21c403b86d60072014c5ff0bf6058c4278196803b0e1400e80290a4e10e2014c093081e007428886de803b00a4049840f003a10141c2803b0872013c03183b31d56238446e88cb123a1b7c2a180831faa0c341cd81d50832027c7b483c080c700ec21c80290126103c027865f058500ee0148385003a1014049840f0076105c03183b309220f042cc844507a6106432082cd1efa569c04140638082090c755403b8052024c207801d080a0e1401d843700c6013424894410781018e32781a103a20c04041403b8126103c1188029070a0074202803b010604641d981810342072c0e081d500c60c343d08633085204440b484910781060624883df078104660268eab11ba124448e83c11faa02a49a2830c8077024c144840e8053007420284350052129c21c4029886a00ec01480830c0217fc2fd846708c210dc1c081632c3d00a6049840f086a00ec00e8405070a1e7c32786df0a7a0ecc0148eaa812700742028093095a10d2049c385003a101404984ab0871024e04983b3011e12641e040938bfe17ec2558439095a10d428b8eab11be23ac08c85430106024c20b85830ede000c20e4119895610e428b8eab11ce21bc7239333082d026630085fb09fe13dc69b403b8a460e1200ec3850302007421c840f09260f04357803b1d4a0ecca25863f0d0a205c2ce86fb023100760c0840f0cca0e1403083c10132076c0ee87690ede10740078461266a007420a8381051e105c20c81910865077630085fd0bfe17ec2c188e911d622fc48f809f085e106430f86290e4a15420edc5110a56388404141c7881e10d42548438837f20743974181801e060436981bd837a54cca099582837b00b406585fd0bf608fa0d6c81f035706dc1464181814e1b5c01680ef035a06040d5869d2b420eac20e41ab835606b6a70802d0c0217fc2fd8c792bce32120d5d5950195065e30085ff25ed064630085ff04e61142043c08d010e163c302418d8f3e148c404416d991e1a04ae28461031a05b40c7d043208212947f8418da34a424c25291a882db05b42b1924e82db194c0b6805d24961294864414d82660534ad0818f2b4200942f483c306ba06342f3832726dd0536ad0814d07864cd2040c22108f2021c046809d01010536ad0802504421b8c0c882ef029a0ddc1b9840b0c760d0a0c8d5a10006063e177933481db06440c781da810b0b2c045808501d903160db80c48213065c08441a7832e087a085c1970215061e0cb833080ef065c03b417b832e0eb20b8c197045903e60cb80f88293065c0bd4145832e0812096c19708e504860cb81bc8047065c011411f832e1d5206cc19701b1046e0cb820a8233065c1044113832e2262086c19703c9040e0cb814880c7065c031409b832e026a07bd4db09ee4dc202fc1970372177c0e2805e81e706fc16c862304a103c639b8745097d03b60cb82210c1103ae112855881bb003c9a440d78b9e035a06dc00f1099033e0cb8687001e0b2c40b8103040d03260cb81fe81874fb409682ba813b065c32640958a4e14a403e408184420cf203dc00f045101ae1ba800306e101568a6805522a601ac245914a80d701ac8a486d920fe01548a984a5229901ae02a9153093a453202ac055036e00b48a6806b2296121c8a494b301961b5ca749619047501ae02a86af0db24524077849b226e45441e98485229e01f428d8961057a446202ad07f229a015424f914900c3003c0d7405983ee227c16c40379cfe096a017c657072900361cb85bf16fd00261068d210ba1000e006806b01ee000c01b8009012a00bc1fc82ab271900be040806100120034001803100d603dc184809d005e4a640b1852b16b64ce4489884306f2016441980c921da478402d92ab01da01ea017c09d00c2000c006806b01ee0c2423081632aaa00bc87b409d800601740068163001a000c018806b01ee0464421883300f60184001830901d603c4aaa9106812b1cfc04a82952669025604080610012) (q (ReplayFast.packedGroup 6 0x186020914300c241f4033913d0d4a12848a2404180d612d4030907d008244e4033913d08c244ec233900300ba197ca0e8511009e16c464e858900fa155c381844b1186230476a84ed09e244ac2c580f5046e4da435987dc80d7018483e80412272019c89e865f283a02a423f806b0bc23da2035c06120fa019c89e9533228a12848a1406780c241f42459145001e019603586d280c3010489c806500c212948a24065891a44f2020c02d00ca445c24f907d087612748a28041200603745ef8487093644f48a186af07a60852032c49f20fa0134243955d2279010602084672271010689f849f090e44f403c907c803b4cd40168041003a08d440f823b266a00743478235103e06cc17f802d29c6504c26795e708ca1184061809709d61ce402b4041a66a0bfc06d81b705fe01040dd839d266a00b4007823507c6207c0408065180a303460380d705b21b84563406581020104001817d266a003c2f881b705fe06ec033856b25ea08d440f802d010e2744a5a851108c209a41f182cb0d1e28a402b835d06c614dc259806503c2508c35c80850761021e0408041000605f499a800f0be206dc17f81bb00ce2c0c2b540678082000c040817d266a003c11a881f005a2ce4581802d266a003c11a881f0082000c0408b3909d60f8cae881b705fe06eca7184690cbe10fc79582d902d612cc1ea82c30be64ec4a2f80670b5d0206020814b077600b40209335001e08d440f85f1036e0bfc0dd84650ad605d4233814b010e13ac02b835d0101021e17f81b705e64d4c3a980e1266a4d8c007846529c6119ca6e826a80834cd417f82cb036e00b400e884d012e052c233868501be0bf4afc817724b6021c02095c881bf025c0a5808d266a1a14347801d05fe17c40db82f305961bb436382a3097e0acca1140dd85020a1488b40d381e6066435484bf056a523a067d4df00264f32064d2d30f424b5205fc3c9014b02441d2409f930e025a04cc27f2a4d02161a091bd02c60a9c1624005800a22a203bc1d50acd01b699384dc80d700a40654067a61e508a031c02d040609742ae4041814e537201dc38907220a6a014c0290e7a021403580290e6e10440368221026601041b6806300ce00ec0d1881a80cf04cc1108411293632d40f0801f27ca046c08480430546019c1cc4063882204cc020822100d600a43df8cb527ca010c04e404180d600a43a382d300c60f8c014834b2b7a04cc035841100c601dc1a2949b03c20b5c020407780d608842f480290e7a1d1c0e080770226053a035c41100d604cc0764085805a17a4ae5406d80c60c3c014406b805a00a42f4873d2b95018e014874700c50016002882c80c7018c014873d114d01a639b87450435018e208859b0266018c01487c3044207343af808480c7305c1e18063130e05fa031cc1704420f0c01d80290f761ecc064865d0382397416580630e26206c1a184bf27520ac4021814480c700a43e1836c805301a40318029059601b42f185eb00d6074c0169583036e080c40b869b013e1b2c36487b51c4204cc08f87e708e2142c069406b80d2560c0368029102e1044035809f0f6a026408680c90b39027e0cf83af019d01b6b008411013e01b4014409f902e0a3404cc0290d360c1a037c815067101b634f82ce80d301a401482cb0822580409a806d048e0fbc0ca92e704c20be412487cb102e1052036c063005201a4208813501be52dcb00837706de04aca0d880b0f96205c1674069836e01a4014841100c60b2c036837700de074409988150f7a530401680838a1603a2037c37706de171c09e8121021a0bec17c806f04ba0492036c0690052020c20885eb1c8e01b4123936b0e42105417c4083902e0372036c04d1cba0fbc3b9832f033e0be2034c5e31dfa504c25c40638822020c016806303be17ac03480290bd201b2042c0850291020e0418099013e17ac569409f882201a416796008133018c208806b00520ee4288809f07fe018c208809900d5027e02793a9265e206a04cc3211acd020e007881700520b2c2a585dd1bed018e03180290596020c1e686950d161dd40e980f88107018c01485e908225754016806d87862742031c06301dd01a61e2802880c704fc710404182a64cd201dccab02a2010c096402988224cd4323801d801e4cd2005c1cf04e90016005801d06c2001420b400b800a105c020800b02c600741b38115007605fc016841d061a109459940158b0a23bc4258839000219ea002c03b086e002c002852902c6027a002c005070210e40058015003a19a40278463086e5854af283b28017020c0058062804f14fc5a4400b802a00740058083009614fc013802900da0054025801d0a7e00a438893d30596041c015836301324ddc0d38069021d0266165804b005254dc5a4861900be1f8c6c4406d802a007429f871127a6001405180a9014a046c08985612a6e3e442478f82805308941118b48804f0054014802703e20c62014c015003a0b2c0838f7b0096001405180e30056026403685211f2e3e42013c0150096009c05281b9018d009e00a801d0a7e1c449e98289009600142fd809b0216044c0ad8561004e54dc0c58e8d1f22073c77485211e860b2463f400b8106010400e802902ce002a020c437007700142328380805300a4020803b0765027e2ff85fb116e094a01dc5ff0bf6) (ReplayFast.packedGroup 6 0xa4147869d06c60d2c1ae877900ca53a4a2a8c5725ca075c440405f86c60d2c1ae87790cba01840108693193a0b2c65a805f0795019634e80dc809b41540b0915a804b018401240438d3a019434e868d00f6010c16586d301e21abc18b40438d3a0b2c346869f0086197436984610f8203c43a3878d00f21ac496f8e471ca6107c177825480871a74012c0c301b90086012801f266a0a5c14c869f0d2e032c2f494e91e5e074403b401f804a11940218467009a052cae68503003e0c2ca7182de803f0094026814b287e1f94112808d0086119c00f8021029619e4068892b00cd013601284650086119c148869f009a007e00f936a809b0244440880300960b6c3ef40438186009641f808b008602140f680d1052250040268025018e36a40538f3d2b5e0992042c08b00860212045c01d0d3e119c045809d0f55022e00e829108ce4dac07d808b170a2b12045d36b005a02b405982f5000a31445a5407f805a157203cc6310c821abc3ca404b80960b7a005c00b28d101c6230800f018601c200fc0b311010016ac180cd192e001400e83b9003e2cf42de9474803f00741dc81b7071a560c07087ef04ba022c19a8616800b01e4648801f15720b6462e807f01f22cf40a3839d083601e4648801d18e60f1464b857f0af232040028c8680ff3174639807f167a028c1d180a5192d028e03c8c9100fe560c55c8b3d01460b640548c8101760e0c08a82d918e6326415c85d52ae222bc42b8049036902ee03f8b3d05de0072054c079192231cc00e81b7059603ac05d8013004232643789571053a0abc45483d918cd01fe62e814700f2324463983a101460b6420d801d157202a40028c870af22462002c2111d7a01fc16d8c99191a31ecab8818901aa0012054cc7318ba0e840af80a305b2320408b8041002e2d240a181011902057c2bf87cd1272325a051c0791922007eac18c7318ba053459e83a1042e00a464c8807044606dc0668c97015232042f3813f003e319c0518427064622a4125889b110230fc14e80ef278e518435b85ad191902a603c8c91029a15fc59e40a5814a007203cc0a9192e15ec640860b00f2078a054c01d017e182c06681e281470b54633802907e6326202fc5030b51002e09f801d078a042400580a3014e0312005c00b06c6041c16581b9038a017a005c12b06c60b2c0dc81c50016017e02f810301f9002e1b1800305a6002c0998b9f039e074405180a9014e064c071944d0e31042634e810881c7274407187d10b2a1712084c109021604cc33a410b859607147a9815d0236017a084cb9f02661a6438c40fd809e11a207dc091003903e61e1801c805700ac12f864280971ac40254011802204e2012c133004901b6001806c813300b404c40f78066242a07ac271003903be0ec81d68183012455d80c11521038e160831305c652a2028c01d0d3a1b4c02880292b06005c0db87d50de236a4097801d11020974a0980c501c600b41bf8e2101de3e5439e87bf0261038eac181b7002e049c3ea86f080a3199c20a81f50d3a0a2c440404b8d724daa00bc1410096007400b801300221a745698b050aea15fc079404b81c6012c00e869d01da1a7c582858101e9012e00e804500a21a7414d958304ba0074022805104e200b402580170026004434f80c302da15d428540f5826e03ca06ec01d01ba03b400e83c30b0203ca06fc02d01be2aa2079c02d17fe2cf2076c02d10ed039e3a38e4681c70f1400e40bd878a0f0c01680dd017a111c43485811139037e62c832518b902f601683c50786203406f80bd1665037e40680df064a02f453840df901a02f459e40dd878a2c1205ec223017a1a74069c57f160902f630d8ad2816b2ab42728c728163119c1d24035806a4c1204fc39f24b5001e13e81670ede0dec1da8891112e21fc41b8007081101ce03980fa813712e473a4035917a20e401a409390c60aa2024c0bd009101c606d841e80db0a2c04f404d8522052a006c741009a02c430d8ebd00fe0b6c06194e9262618543f187e10a6e15142b49327276a07e40388093013601b41f4832d001901b639c806d06d9026e1a583e701e5024e03894e90162030c06580e680e30d7430a853726261f8c9da93270162186c03f82db01860fc404985ec801b0cfc2f6800d0752142c26b86c308024a1a026c3670cd6037422c807f05b6030c026847d01be026a026c66b0462037422d80c300e21dcc02682770056037c08d40719d7a0d54335823101ba116422d80b50c2a179c39c84bf061e091403840b58162030c05a40b18a82185204dc8fd016211fc96e8b55013501c607980d300e2251c2738a5481bf037430a854129d2055c100845908b6186c75e82db01860d9c335823101960c3c2d980d3016a4c3c06240dd86a214dc30a409395960c74285407f8bb2024a01ec03d080601fa06dc1af2b1e132a061c0c30c26035e007809d019b1a7c00e40c3801e033204ec16f0da5021e0bc82fa80f3570400e404f803a1b7c72b80790d3a013c04387730dae028c06240878d3a0ddc1478085a7522202040c19d259e145c96a407d830a2df426c8a7e80f300743ed80cb03aa197c20581c9039e0904145828f06e64b7c027854d013a0e3ca82406b8f3e4a12033c1870de1018634e801c808344fc033913d008201840358477228612848a2800f2895)))) (q (q (ReplayFast.packedGroup 6 0xc0368027210a433433090a7003e442413c802f1ff20a5c74f402f800e14a401f805b0cf620c441c8871117a10f430e86511772096488390af05d2010c067401f800e00548668027210a429c5df90bd006a1dbc7fc834d21b6008475d800f003d009e866802706d64422013c0271ff2001c32a93050a4e1dbc45c89172a62014a013c00706d644241a990bd0a4e1dbc0f3888d06f207b4853401f8f42441a00ac0152212007c01190cc803f00548848165210a0dac00a9109000e4274016827f17be059c7fc815f02ca421402280070a2a14848819105004e074c3d68051258900560af8015219a059c7fc814b0d3a007a00ac15f002a09c40a58ff902c64214140835f213900560af8015213a00bc1498ff8805f005484e816306be421200ac025000e149c11c947717bd001e8738007210a00540b1804a802b00c484e8007210a0054884852b01ea439c233802f1ff100c600a9109000643343b790e708ce001c0bf90851ff2058c0168387167d00568738007002a008c86684671ff203d48428031260255a441a93211646440c29d8e46802b439c0039085006203d484e8023219a0264436883708ce3fe4ab49300800f439c471800b21ce03d40038015220e436c884864f009a43343b7804f08ce3fe40b380550e4e24944178425076d0156382805386a642f2027c007009a43343b7800b21ce03d400a91070c9e014c84e82e52a761444b09404da1ce03d40038015220e193c001909d05ca08f44358917069242f40c683d5220900c6018804b88ce3fe201cc333081a0db201bc0610041005647180250162003c167400b806e002c003804b0072238c00a806b2511012e3cc8047801e1b4a01cd28711c6005201bc3d5001500ce2b88c6e802b16440644007801603d40038015027600ca00ac8e300a6584c1ad8015009e00b43b4846108ce0d9432f823300a614f401b800f035e105417080c3167100de01684610cbe01743b7906b239e11ec96b81671775005600a80338cbe394a00ac461027e19e41b2865f027614f42a180330466014c1a780150b5607bc0fc81eb0c2a1c8c00e869d04be1a7c5a340158a8e14f42a18233003a1a740168015006e05cc03782a0806f57845824015a5aa00548e54033804a119c04b869f0d3a2c12003c0f5000e002a00ac08106ad001e1b2835b06d20d3c0278467002a11840039041204a40d482f901b1ff20dec01c825b053e3b12003c033260e00dc8d29187000e467a01bc657268221b441b803723b255a48f140378cae4d044358895122e21b441b8865104600dc0b39569034a488201bc6572406492ca98957b0e8500ce3b791d92082492c8d293071d8a195c4328743104653d200ac46724ba41ac8f58047260e0dec23092bd006e55a2005c717003a002c14591b9051e49041489055002a03dc0578653255a010c9554015801600741489055002a4a5414591b900660a3c92082712ae90056005801d051e490434e801500960894076869f2b822c142bd80628097002c00e829120aa0a3c9208167003a1a7407940158016007412f829120aa0a3c920869d046600540b3804b036e0be426780b301e6036400b817e8097002c00e825d05220a3c920802d282a1a7c9bb850a802b002c00e825d04be0a3c920802d05e209b434f850a8017007413881b7005a477c34e804d23721c5c17494cd05ee0bec0f9820101ca02ac02f802500460a6406e818320aa182c025805b0066002c091915b0cde19c494a845f00aa155400a405f85d20b2c8dc91df04e2490414d8465252a21cc43a8871110a219404c915b002e017c31e9217111e4a9a026c69d0cc2220402684152555013614586bd00ca0a5c14582950d3a560c92081b7010e0a2402680f280cb217c9b5405d81d2063c02e924b219a027c03b92591ca6023c032405d80f6023c02e943900810176018816300f2433c864871b0aae017426a84e31cf2112a03dc07b094a128c932407ba1a612848684079894a493c05c926080ef492c866809f24b250e429a8065808202e492b405785d605b200ac16300290006000800d803a0f141e1869d01a603ca000c001003a0ee41e1800d007a211c11380571102560ca09809a807b007434e8ad2800303d403280250006309401682ed10da21241ee812903f6000401e406780c20012032c0f90499017e0828607030e1dc202ac095255a14ac8ad4023803a0f0c006c0550e6e008c02a800d0ef20d74012865d02aa167c02f888910324c4c0f881f30ad20b443ef405f8cba1de402a802506ba00340aa859f0fc6222498981f305a22ca2011c0550ef21974006834b049a0d74012871100ce05542cf890d0796008c3f187f3038611a402f817080471de4012835d001a015438880670cba0d2c0aa859f121a0f2c011959100bf0c0c032402386ba1de4012800d00aa197402f846111121c44181881916d6008c6d4936a80cf1c64181850680ab018432e8779001a1d2c386870f06c655ac1a5824d06ba017c2cf805504ce098c1f385f503f2019c2e1405580aa2b4c28c904b02c603ca033c61501fe07c42b48730801b018432e87790b3e00b407980dd0e2e001458281b70af20bec0f9800d2b71017e1ae805f00ce1a7405e406786ba0d8c02f81df0ef2018432e80210c7605ec34985410e95017e02f80671e5e0192033c05f0396) (ReplayFast.packedGroup 5 0x142bf8abb037e15cc559403580ce13945588a710afe1a7c55d403380ce032c019800309ca135c557403385b201640248501156a2abc5388aab1fbe045ca339408805f00743c3878900690036006803c805300bc014857f0065008603a8006803f007c2ed87bb0041012e03080dc808f0184076401b80c2006a022c061016d010e03080568067018403e403180c200c2017c0610ad900a60308328804b01845824021a62607cc030832d0189007e0149450802b008435d8592801300b4017850a800f00dc8208007207a01c4821848b031e1b6481f40078012410c06b80092086011c21d83f70012410c7da8006801312748204005802a001400488170355002600a8005001215f40d68c708013005400282d90ba600241ce801f152a214c45584270d32169a00fc57f002a001434c80c0802b0b6408b85d300120e7400a801f102215fc45785730afa215c54a803300921b9402182db1565005637a80cb0012009405a85010029009616c81170ba600941ce88110afe22bc2be8857152a06c406080490dca1cf41528ab480871bd416c81170ba600241ce801f102222bc2b98857152a06c4060804915662ad455787590f2e135c050935d103a1b9200fc0cb004a140400f90df06b6422a019c2d9022e174c0048a95006650240248aaa80672ccc6308117280d006e01780f28023006c0084031871a0072017c01d078600bc10c801d0d3a13ccac1402f803a1a74ac181b7018a0bec148828b04be05fc01880b3003a1a740629583036e0bec148817f023a0e3400e8091014a1a74007829b03fa0bbcac180c504be00c4159801d0d2e1a74048802d00ae4dac230802f28562c1406f807f074600ca007c0c3000f011c0148007001e033404e800f0f5d001e0238029001e1af421d80710196118400380db009200b40028aaf156e0b6436d8c5280570b2c015403f859601a201ac2cb041d00c61658574805f0b2c3ce402785961e3a010c2cb0491007e36194868007007c010910900064274011802e803f00c400f800f004d00c600f800f00610086001909d000e00b4a08401f800e007c21d802108d100be13f90cc803f001c00f8021005e149c8848521220a4334001909d1ff20a0c5bc90850a2a440c3d6843b04524daa017d0cd000e000c84e89e91ff1007e232801f004a000c0179477000e3fe4001909d0cb2005419590a70d062004a0891088063001c001909d087600c2017c007004a000c84e843b04e200bc018cbdf043a149c29492c504de440c88487ad210900be0128027800651da00fc0232212007c3998ff8803f001c29387690006427400a85f9272a429c03990bc8007)) (q (ReplayFast.packedGroup 3 0x12003c163000d002e01b83a48007002c001804a8017119c04b869f0006011c00d85810049000e009801d0d3e0094230802d00ce0efca718003008a006c0db800f08ce10ec5568c6b09be002c049828f037600640f993130fc615acad54013803a1a7c012802d00ce118400d83250af22acc2b2857f0079001617d87168007003c73884c70006007c39e87c3070617a406585e50b622064002802d26d6039c471801306964d3448d40138072020a002c73d01964dac073875700260014019802905c900163a28737007e133c22a82b70029000e1c185e9019639c42f2802f02b20fb400e802d006a000c02c804914e2) (q (ReplayFast.packedGroup 2 0x6dc004857f0d2e00840078007007a005c097802b005e00b401480312816010a004c1b70012004c0188335003e00441008015072616cc044803a805700ac38b401180221c5a017c32f0e2d00b6321871680533cf438b401fa96e1c5a00cc0e50e2d00560708716800f001c02040138e2e09740044005836e) (ReplayFast.packedGroup 1 0xe80070096000c011828f000a005400c800d004e00042a985e70195001e00580250036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34860 : (runProg 6 (evenMask 217) (s34860,get4 s34860 0) p34860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h72 h86 h88 h90 h96 h100 h102 h104 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3265 63),Z6731,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4508,Z7569,(R u79 Z751 79)⟩,⟨Z1520,(R Z5195 u86 86),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6059,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R Z166 u36 36),Z3555,Z6891,(R Z166 u36 36)⟩,⟨(R u24 Z982 24),(R Z4749 u72 72),Z7710,(R u24 Z982 24)⟩,⟨(R Z1920 u102 102),(R Z5400 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2635 113),Z6188,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7015,(R u65 Z434 65)⟩,⟨(R u24 Z1184 24),(R Z4893 u72 72),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2119,Z5700,Z2119,Z2119⟩,⟨Z2912,Z6416,Z2912,Z2912⟩⟩,⟨⟨(R Z616 u108 108),Z4092,Z7172,(R Z616 u108 108)⟩,⟨Z1364,Z5035,Z1364,Z1364⟩,⟨(R u44 Z2261 44),Z5862,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3127 63),Z6570,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3317,Z6768,(R u65 Z28 65)⟩,⟨(R u79 Z785 79),Z4622,(R Z7598 u104 104),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5262 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z218,Z3598,Z6915,Z218⟩,⟨Z1031,(R Z4781 u72 72),Z7744,Z1031⟩,⟨(R u38 Z1938 38),(R Z5443 u96 96),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u116 Z2695 116),Z6220,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z484 u26 26),Z3847,Z7052,(R Z484 u26 26)⟩,⟨(R u24 Z1200 24),(R Z4921 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u44 Z2147 44),(R Z5740 u96 96),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨Z671,Z4164,Z7221,Z671⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨Z2330,Z5939,Z2330,Z2330⟩,⟨Z3195,Z6606,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,(R Z6822 u104 104),(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4664,(R Z7645 u104 104),(R Z888 u26 26)⟩,⟨(R Z1763 u102 102),Z5303,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2534 113),Z6126,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3644,Z6969,(R u38 Z267 38)⟩,⟨(R u24 Z1077 24),(R Z4806 u72 72),(R Z7797 u104 104),(R u24 Z1077 24)⟩,⟨Z2002,Z5506,Z2002,Z2002⟩,⟨Z2768,Z6258,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z505 90),Z3880,Z7112,(R u90 Z505 90)⟩,⟨Z1280,(R Z4951 u86 86),Z1280,Z1280⟩,⟨Z2179,Z5825,Z2179,Z2179⟩,⟨(R u90 Z3007 90),Z6496,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z706,(R (R Z4271 u86 86) u96 96),Z7257,Z706⟩,⟨Z1430,Z5125,Z1430,Z1430⟩,⟨(R u38 Z2357 38),Z5986,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3221,(R Z6640 u104 104),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,Z6854,(R u1 Z104 1)⟩,⟨Z950,Z4712,Z7676,Z950⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5352 u86 86) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6148,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R u79 Z340 79),Z3701,Z6991,(R u79 Z340 79)⟩,⟨Z1093,(R Z4876 u72 72),Z1093,Z1093⟩,⟨(R u38 Z2044 38),Z5636,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),Z6302,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z579,(R Z4022 u72 72),Z7135,Z579⟩,⟨(R u90 Z1329 90),Z4998,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2230,Z5841,Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z6542 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z723,Z4354,Z7360,Z723⟩,⟨Z1491,Z5170,Z1491,Z1491⟩,⟨Z2381,Z6016,Z2381,Z2381⟩,⟨(R u127 Z3248 127),Z6699,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3269 63),(R Z6741 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4527 u96 96),Z7578,(R u79 Z755 79)⟩,⟨(R Z1526 u26 26),(R Z5205 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6070,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u100 Z177 100),Z3561,Z6897,(R u100 Z177 100)⟩,⟨Z999,(R Z4760 u72 72),(R Z7717 u104 104),Z999⟩,⟨(R u38 Z1926 38),(R Z5406 u86 86),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6196,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R Z7021 u104 104),(R u65 Z446 65)⟩,⟨(R u24 Z1188 24),(R Z4899 u72 72),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2131,(R Z5725 u96 96),Z2131,Z2131⟩,⟨(R u49 Z2930 49),(R Z6424 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4104,Z7190,(R u15 Z622 15)⟩,⟨Z1371,Z5040,Z1371,Z1371⟩,⟨(R u44 (R Z2268 u36 36) 44),Z5869,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨(R u127 Z3152 127),(R Z6576 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z6782,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4630,Z7611,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1659,(R Z5267 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2518 49),Z6099,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,Z6934,(R u65 Z227 65)⟩,⟨Z1045,(R (R Z4786 u72 72) u86 86),(R Z7750 u104 104),Z1045⟩,⟨(R u38 Z1942 38),(R Z5460 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2719 49),Z6230,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z489,Z3858,Z7080,Z489⟩,⟨Z1247,Z4933,Z1247,Z1247⟩,⟨(R u44 Z2151 44),(R Z5748 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2988 u26 26),(R Z6468 u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z689,Z4176,Z7236,Z689⟩,⟨Z1404,Z5072,Z1404,Z1404⟩,⟨Z2343,Z5958,Z2343,Z2343⟩,⟨Z3199,Z6615,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R Z6832 u104 104),(R u65 Z65 65)⟩,⟨(R Z913 u86 86),Z4678,Z7651,(R Z913 u86 86)⟩,⟨(R Z1786 u36 36),(R Z5314 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2538 113),Z6131,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3661,Z6973,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1081,(R Z4811 u72 72),Z7807,Z1081⟩,⟨Z2022,(R Z5600 u96 96),Z2022,Z2022⟩,⟨Z2781,(R Z6266 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z519 15),Z3884,Z7118,(R u15 Z519 15)⟩,⟨(R u90 Z1317 90),Z4962,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2183 u108 108),Z5829,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u90 Z3011 90),Z6512,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z711,(R Z4298 u86 86),Z7270,Z711⟩,⟨Z1440,Z5135,Z1440,Z1440⟩,⟨Z2361,Z5992,Z2361,Z2361⟩,⟨Z3225,(R Z6652 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R Z6867 u104 104),(R u65 Z118 65)⟩,⟨Z965,Z4728,Z7689,Z965⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z5362 u86 86),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2575 113),Z6162,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3725,Z6995,(R u79 Z346 79)⟩,⟨Z1129,(R Z4880 u72 72),Z1129,Z1129⟩,⟨Z2083,Z5647,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6315,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z586,(R Z4036 u72 72),(R Z7145 u104 104),Z586⟩,⟨(R u90 Z1333 90),(R Z5006 u96 96),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2238 u108 108),Z5848,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6546,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z734 15),(R Z4428 u96 96),(R Z7381 u104 104),(R u15 Z734 15)⟩,⟨Z1497,Z5177,Z1497,Z1497⟩,⟨Z2390,Z6027,Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z6712,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3273 63),Z6747,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4538 u96 96),Z7586,(R u15 Z761 15)⟩,⟨(R u90 Z1545 90),(R Z5211 u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2496,(R Z6075 u104 104),Z2496,Z2496⟩⟩,⟨⟨(R u100 Z187 100),Z3581,Z6904,(R u100 Z187 100)⟩,⟨(R u116 Z1006 116),(R Z4766 u72 72),Z7732,(R u116 Z1006 116)⟩,⟨(R u38 Z1930 38),(R Z5412 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u116 Z2686 116),Z6202,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3774,Z7036,(R u65 Z452 65)⟩,⟨(R u24 Z1192 24),Z4908,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2136,(R Z5729 u96 96),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z6442,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4110,(R Z7195 u104 104),(R u79 Z647 79)⟩,⟨Z1382,Z5045,Z1382,Z1382⟩,⟨Z2304,Z5886,Z2304,Z2304⟩,⟨(R u127 Z3163 127),Z6587,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z6807,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4640,Z7622,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5288,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6106,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,Z6940,(R u65 Z238 65)⟩,⟨Z1064,(R (R Z4792 u72 72) u86 86),Z7757,Z1064⟩,⟨(R u38 Z1946 38),Z5483,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2733 113),Z6242,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z496,Z3864,Z7101,Z496⟩,⟨(R Z1260 u26 26),(R Z4940 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2155,(R Z5752 u96 96),Z2155,Z2155⟩,⟨Z2994,Z6480,Z2994,Z2994⟩⟩,⟨⟨Z694,(R Z4210 u96 96),Z7244,Z694⟩,⟨Z1414,(R Z5083 u86 86),Z1414,Z1414⟩,⟨Z2348,Z5964,Z2348,Z2348⟩,⟨Z3208,Z6624,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,Z6838,(R u65 Z69 65)⟩,⟨Z926,Z4688,(R Z7660 u104 104),Z926⟩,⟨Z1791,(R Z5323 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2547 49),Z6138,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z300,Z3675,Z6978,Z300⟩,⟨Z1085,(R (R Z4851 u72 72) u96 96),(R Z7822 u104 104),Z1085⟩,⟨(R Z2028 u104 104),(R Z5605 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6278,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3988 u72 72) u86 86),Z7124,(R u79 Z544 79)⟩,⟨(R u90 Z1321 90),Z4983,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2187,Z5833,Z2187,Z2187⟩,⟨(R u63 Z3025 63),Z6527,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z715,(R Z4306 u86 86),Z7281,Z715⟩,⟨Z1454,(R Z5144 u96 96),Z1454,Z1454⟩,⟨(R u38 Z2365 38),Z6000,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3229,Z6667,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z6879,(R u65 Z129 65)⟩,⟨Z970,(R (R Z4735 u72 72) u86 86),Z7695,Z970⟩,⟨(R u38 Z1880 38),(R (R Z5369 u86 86) u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u49 Z2610 49),Z6167,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3733,Z7001,(R u24 Z372 24)⟩,⟨Z1167,(R Z4885 u72 72),Z1167,Z1167⟩,⟨Z2107,(R Z5659 u96 96),Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z6326,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z602,(R Z4048 u72 72),Z7151,Z602⟩,⟨(R u90 Z1337 90),(R Z5010 u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u44 Z2245 44),Z5854,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3093 u52 52),Z6555,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z743 79),Z4458,Z7436,(R u79 Z743 79)⟩,⟨Z1503,Z5181,Z1503,Z1503⟩,⟨Z2397,Z6032,Z2397,Z2397⟩,⟨(R u127 Z3256 127),Z6719,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3293 127),Z6753,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),(R Z4546 u96 96),Z7591,(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5245,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2504 u104 104),Z6080,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3587,Z6908,(R u1 Z201 1)⟩,⟨(R u116 Z1016 116),(R (R Z4773 u72 72) u96 96),Z7739,(R u116 Z1016 116)⟩,⟨(R u38 Z1934 38),(R Z5416 u86 86),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6208 u104 104),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R Z480 u26 26),Z3829,Z7042,(R Z480 u26 26)⟩,⟨(R u24 Z1196 24),Z4915,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u44 Z2140 44),(R Z5736 u96 96),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),Z6452,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4120,Z7217,(R u79 Z658 79)⟩,⟨Z1392,Z5051,Z1392,Z1392⟩,⟨Z2326,Z5907,Z2326,Z2326⟩,⟨Z3177,Z6600,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z6816,(R u1 Z41 1)⟩,⟨Z864,Z4652,Z7635,Z864⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),Z6120,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z249,Z3637,Z6961,Z249⟩,⟨(R Z1071 u86 86),(R (R Z4796 u72 72) u86 86),Z7768,(R Z1071 u86 86)⟩,⟨Z1989,Z5497,Z1989,Z1989⟩,⟨(R u113 Z2745 113),Z6250,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z500,Z3874,Z7108,Z500⟩,⟨(R u90 Z1267 90),(R Z4946 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2169,Z5820,Z2169,Z2169⟩,⟨(R u90 Z3001 90),Z6490,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z702,Z4242,(R Z7250 u104 104),Z702⟩,⟨(R u90 Z1422 90),Z5090,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨Z3214,(R Z6631 u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z88,Z3458,Z6844,Z88⟩,⟨Z940,Z4698,(R Z7669 u104 104),Z940⟩,⟨(R u100 Z1799 100),(R (R Z5341 u86 86) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2551 49),(R Z6143 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3686,Z6984,(R u15 Z315 15)⟩,⟨(R u24 Z1089 24),(R (R Z4855 u72 72) u96 96),Z7839,(R u24 Z1089 24)⟩,⟨(R u38 Z2034 38),Z5627,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2806,Z6288,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4006 u72 72) u96 96),Z7129,(R u79 Z555 79)⟩,⟨(R u90 Z1325 90),Z4988,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u44 Z2193 44),Z5837,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3050 127),Z6536,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z719,(R Z4328 u96 96),(R Z7336 u104 104),Z719⟩,⟨Z1471,Z5166,Z1471,Z1471⟩,⟨Z2375,Z6006,Z2375,Z2375⟩,⟨(R u63 Z3235 63),Z6672,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z162,Z3517,Z6886,Z162⟩,⟨(R u24 Z975 24),(R Z4743 u72 72),Z7699,(R u24 Z975 24)⟩,⟨Z1912,(R Z5393 u86 86),Z1912,Z1912⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6174,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,(R Z7009 u104 104),(R u1 Z415 1)⟩,⟨(R Z1179 u88 88),(R Z4889 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2112,Z5683,Z2112,Z2112⟩,⟨(R Z2880 u52 52),Z6402,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z612,Z4076,Z7161,Z612⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨(R u44 Z2252 44),Z5858,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u116 Z3112 116),Z6564,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u79 Z747 79),Z4488,Z7451,(R u79 Z747 79)⟩,⟨Z1510,Z5188,Z1510,Z1510⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z6724 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3266 63),Z6736,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4512,(R Z7571 u104 104),(R u79 Z752 79)⟩,⟨(R Z1521 u26 26),(R Z5196 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6062,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R Z167 u36 36),Z3557,Z6893,(R Z167 u36 36)⟩,⟨Z984,(R (R Z4752 u72 72) u86 86),(R Z7712 u104 104),Z984⟩,⟨(R Z1922 u102 102),(R Z5401 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2636 113),Z6190,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R Z7016 u104 104),(R u65 Z437 65)⟩,⟨(R u24 Z1185 24),(R Z4894 u72 72),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2121,Z5703,Z2121,Z2121⟩,⟨(R u49 Z2920 49),Z6418,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z617 u108 108),Z4096,Z7176,(R Z617 u108 108)⟩,⟨Z1366,Z5036,Z1366,Z1366⟩,⟨(R u44 (R Z2263 u36 36) 44),Z5863,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3128 63),Z6571,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,Z6771,(R u65 Z29 65)⟩,⟨(R u79 Z788 79),Z4624,Z7604,(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5264 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2512 49),Z6095,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3602,Z6916,(R u65 Z221 65)⟩,⟨Z1032,(R Z4782 u72 72),Z7746,Z1032⟩,⟨(R u38 Z1939 38),Z5447,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2700,Z6226,Z2700,Z2700⟩⟩,⟨⟨(R Z485 u26 26),Z3848,Z7066,(R Z485 u26 26)⟩,⟨(R u24 Z1201 24),Z4924,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u44 Z2148 44),(R Z5741 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,Z6462,Z2977,Z2977⟩⟩,⟨⟨Z679,Z4168,Z7226,Z679⟩,⟨Z1401,(R Z5057 u86 86),Z1401,Z1401⟩,⟨Z2338,Z5947,Z2338,Z2338⟩,⟨Z3196,Z6607,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,Z6827,(R u65 Z62 65)⟩,⟨(R Z889 u26 26),Z4668,Z7646,(R Z889 u26 26)⟩,⟨Z1765,Z5307,Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6127,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z268,Z3647,Z6970,Z268⟩,⟨(R u24 Z1078 24),(R Z4807 u72 72),(R Z7799 u104 104),(R u24 Z1078 24)⟩,⟨Z2015,(R Z5587 u96 96),Z2015,Z2015⟩,⟨(R u38 Z2769 38),Z6260,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z507,Z3881,Z7114,Z507⟩,⟨Z1287,Z4953,Z1287,Z1287⟩,⟨Z2180,Z5826,Z2180,Z2180⟩,⟨Z3008,Z6499,Z3008,Z3008⟩⟩,⟨⟨Z707,(R (R Z4272 u86 86) u96 96),Z7259,Z707⟩,⟨(R u90 Z1434 90),(R Z5127 u96 96),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2358,Z5988,Z2358,Z2358⟩,⟨Z3222,(R Z6647 u104 104),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R Z6856 u104 104),(R u65 Z115 65)⟩,⟨Z952,Z4716,Z7677,Z952⟩,⟨(R u100 Z1848 100),(R Z5356 u86 86),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2572 113),Z6154,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3703,Z6992,(R u79 Z341 79)⟩,⟨Z1094,(R Z4877 u72 72),Z1094,Z1094⟩,⟨(R u38 Z2045 38),Z5637,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2834 127),Z6306,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4024 u72 72),Z7136,(R u44 Z580 44)⟩,⟨(R u90 Z1330 90),Z5000,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2231,Z5842,Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R Z6543 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R Z7363 u104 104),(R u15 Z726 15)⟩,⟨Z1494,Z5172,Z1494,Z1494⟩,⟨Z2384,Z6023,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z6700,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3270 63),Z6742,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4528 u96 96),(R Z7581 u104 104),(R u79 Z757 79)⟩,⟨(R u90 Z1532 90),(R Z5206 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2454,Z6071,Z2454,Z2454⟩⟩,⟨⟨Z181,Z3572,Z6899,Z181⟩,⟨(R u116 Z1000 116),(R Z4761 u72 72),Z7719,(R u116 Z1000 116)⟩,⟨(R u38 Z1927 38),(R Z5408 u86 86),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u116 Z2682 116),Z6198,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,Z7025,(R u65 Z447 65)⟩,⟨(R u24 Z1189 24),(R Z4900 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2133,(R Z5726 u96 96),Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z6428,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z634 15),Z4105,Z7191,(R u15 Z634 15)⟩,⟨Z1375,Z5042,Z1375,Z1375⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z6579,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3325,Z6783,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4634,(R Z7612 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5285,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2522 49),Z6100,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z6935,(R u65 Z232 65)⟩,⟨Z1046,(R (R Z4787 u72 72) u86 86),(R Z7752 u104 104),Z1046⟩,⟨(R u38 Z1943 38),(R Z5461 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2727 113),Z6231,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3859,Z7095,(R u90 Z491 90)⟩,⟨Z1248,Z4935,Z1248,Z1248⟩,⟨(R u44 Z2152 44),(R Z5749 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2989 u26 26),Z6470,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z690,Z4184,Z7238,Z690⟩,⟨Z1411,(R Z5073 u86 86),Z1411,Z1411⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨Z3200,Z6616,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3420,Z6833,(R u65 Z66 65)⟩,⟨Z917,Z4680,(R Z7653 u104 104),Z917⟩,⟨(R Z1787 u36 36),(R Z5315 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2540 113),Z6132,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3665,Z6974,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1082,(R (R Z4827 u72 72) u96 96),Z7813,Z1082⟩,⟨(R Z2024 u104 104),(R Z5601 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2790,(R Z6267 u104 104),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z531 15),Z3885,Z7120,(R u15 Z531 15)⟩,⟨(R u90 Z1318 90),Z4963,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2184 u108 108),Z5830,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3012,Z6519,Z3012,Z3012⟩⟩,⟨⟨Z712,(R Z4300 u86 86),(R Z7274 u104 104),Z712⟩,⟨(R Z1445 u96 96),Z5136,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u38 Z2362 38),Z5996,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3226,Z6658,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3493,(R Z6868 u104 104),(R u65 Z126 65)⟩,⟨Z966,Z4732,(R Z7690 u104 104),Z966⟩,⟨Z1871,(R (R Z5365 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2576 113),Z6163,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3726,Z6997,(R u24 Z365 24)⟩,⟨(R u24 Z1130 24),(R Z4881 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2084,Z5648,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6318,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z593,(R Z4038 u72 72),Z7146,Z593⟩,⟨(R u90 Z1334 90),(R Z5007 u96 96),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2240 u108 108),Z5849,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3083 44),Z6547,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z737 15),Z4444,(R Z7382 u104 104),(R u15 Z737 15)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨Z2393,Z6028,Z2393,Z2393⟩,⟨(R u127 Z3253 127),Z6713,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3274 63),Z6748,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4540 u96 96),Z7587,(R u15 Z762 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z5215,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6076 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3582,Z6905,(R Z188 u72 72)⟩,⟨Z1010,(R Z4767 u72 72),Z7733,Z1010⟩,⟨(R u38 Z1931 38),(R Z5413 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6204,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨Z455,Z3813,Z7038,Z455⟩,⟨(R u24 Z1193 24),Z4909,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u44 Z2137 44),(R Z5730 u96 96),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2947 113),Z6446,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4112,Z7198,(R u79 Z648 79)⟩,⟨Z1388,Z5046,Z1388,Z1388⟩,⟨Z2317,Z5887,Z2317,Z2317⟩,⟨(R u127 Z3164 127),Z6588,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z6808,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4642,Z7629,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5289,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),Z6108,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,Z6944,(R u65 Z239 65)⟩,⟨Z1065,(R (R Z4793 u72 72) u86 86),Z7758,Z1065⟩,⟨(R u38 Z1948 38),Z5491,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2738 113),Z6244,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3866,Z7105,(R u90 Z497 90)⟩,⟨(R u90 Z1262 90),(R (R Z4941 u86 86) u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2156,Z5817,Z2156,Z2156⟩,⟨(R u90 Z2995 90),Z6486,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z695,Z4228,Z7246,Z695⟩,⟨(R Z1416 u26 26),(R Z5084 u86 86),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2349,Z5966,Z2349,Z2349⟩,⟨Z3209,Z6626,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z6840,(R u65 Z70 65)⟩,⟨Z934,Z4692,Z7663,Z934⟩,⟨(R u100 Z1796 100),(R Z5324 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2548 49),Z6139,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3680,Z6980,(R u15 Z308 15)⟩,⟨Z1086,(R (R Z4852 u72 72) u96 96),(R Z7828 u104 104),Z1086⟩,⟨Z2029,(R Z5606 u96 96),Z2029,Z2029⟩,⟨(R (R Z2803 u86 86) u102 102),Z6280,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z545 79),(R Z3990 u72 72),Z7126,(R u79 Z545 79)⟩,⟨(R u90 Z1322 90),Z4984,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2188 u108 108),Z5834,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3037 63),Z6530,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z716,(R Z4308 u86 86),Z7288,Z716⟩,⟨Z1464,(R Z5145 u96 96),Z1464,Z1464⟩,⟨(R u38 Z2366 38),(R Z6002 u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3232 63),Z6668,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z6880,(R u65 Z130 65)⟩,⟨(R u24 Z971 24),(R Z4736 u72 72),Z7696,(R u24 Z971 24)⟩,⟨Z1886,(R (R Z5370 u86 86) u96 96),Z1886,Z1886⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6168,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z375,Z3735,(R Z7002 u104 104),Z375⟩,⟨Z1168,(R Z4886 u72 72),Z1168,Z1168⟩,⟨Z2108,(R Z5660 u96 96),Z2108,Z2108⟩,⟨(R u127 Z2852 127),Z6336,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z603,Z4052,(R Z7156 u104 104),Z603⟩,⟨(R u90 Z1338 90),(R Z5011 u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u44 Z2246 44),Z5855,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u116 Z3099 116),Z6556,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u79 Z744 79),Z4460,(R Z7437 u104 104),(R u79 Z744 79)⟩,⟨Z1504,Z5183,Z1504,Z1504⟩,⟨(R Z2398 u102 102),Z6034,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3257 127),Z6720,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),(R Z6757 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R Z4548 u96 96),Z7595,(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5247 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6086,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3589,Z6909,(R u1 Z206 1)⟩,⟨(R Z1017 u88 88),(R Z4776 u72 72),Z7740,(R Z1017 u88 88)⟩,⟨(R u38 Z1935 38),(R Z5417 u86 86),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 Z2691 116),Z6210,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z481,Z3830,Z7044,Z481⟩,⟨(R u24 Z1197 24),Z4917,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2144,(R Z5737 u96 96),Z2144,Z2144⟩,⟨(R u113 Z2956 113),Z6454,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4144,Z7218,(R u79 Z659 79)⟩,⟨Z1393,Z5052,Z1393,Z1393⟩,⟨Z2327,Z5911,Z2327,Z2327⟩,⟨Z3183,(R Z6602 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3370,Z6817,(R u1 Z42 1)⟩,⟨(R Z885 u26 26),Z4656,Z7639,(R Z885 u26 26)⟩,⟨Z1712,Z5298,Z1712,Z1712⟩,⟨(R u113 Z2531 113),Z6122,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z261,Z3639,Z6962,Z261⟩,⟨(R Z1072 u86 86),(R (R Z4797 u72 72) u86 86),Z7774,(R Z1072 u86 86)⟩,⟨Z1990,Z5499,Z1990,Z1990⟩,⟨Z2750,Z6254,Z2750,Z2750⟩⟩,⟨⟨(R u90 Z501 90),Z3875,Z7109,(R u90 Z501 90)⟩,⟨(R u90 Z1268 90),(R Z4948 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2170,Z5821,Z2170,Z2170⟩,⟨Z3003,Z6492,Z3003,Z3003⟩⟩,⟨⟨Z703,Z4248,Z7251,Z703⟩,⟨(R u90 Z1423 90),(R Z5091 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u38 Z2353 38),Z5980,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3215,(R Z6632 u104 104),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,Z6846,(R u1 Z91 1)⟩,⟨Z941,Z4704,(R Z7671 u104 104),Z941⟩,⟨(R u100 Z1800 100),(R Z5345 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6144 u104 104),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R u15 Z317 15),Z3688,(R Z6985 u104 104),(R u15 Z317 15)⟩,⟨(R u24 Z1090 24),(R (R Z4856 u72 72) u96 96),Z7842,(R u24 Z1090 24)⟩,⟨Z2038,Z5628,Z2038,Z2038⟩,⟨(R u63 Z2814 63),Z6290,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4008 u72 72) u96 96),(R Z7130 u104 104),(R u79 Z556 79)⟩,⟨(R u90 Z1326 90),Z4989,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 Z2197 44),Z5838,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3051 127),Z6538,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z720,Z4343,Z7343,Z720⟩,⟨Z1478,Z5167,Z1478,Z1478⟩,⟨Z2377,Z6007,Z2377,Z2377⟩,⟨(R u63 Z3238 63),Z6695,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3521,Z6888,(R Z163 u36 36)⟩,⟨(R u24 Z976 24),(R Z4745 u72 72),Z7704,(R u24 Z976 24)⟩,⟨Z1917,(R Z5394 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2632 113),Z6182,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3741,Z7010,(R u1 Z421 1)⟩,⟨(R Z1180 u88 88),(R Z4890 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2113,Z5692,Z2113,Z2113⟩,⟨(R u116 Z2886 116),Z6404,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4078 u96 96),Z7162,(R Z613 u108 108)⟩,⟨Z1343,Z5032,Z1343,Z1343⟩,⟨(R u44 Z2254 44),Z5859,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u116 Z3115 116),Z6566,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u79 Z748 79),Z4492,(R Z7472 u104 104),(R u79 Z748 79)⟩,⟨Z1514,Z5189,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6054,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z6727,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3267 63),Z6737,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4522 u96 96),Z7572,(R u79 Z753 79)⟩,⟨(R Z1522 u26 26),(R (R Z5197 u86 86) u96 96),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6063,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨Z175,Z3559,(R Z6894 u104 104),Z175⟩,⟨(R u24 Z987 24),(R Z4756 u72 72),(R Z7714 u104 104),(R u24 Z987 24)⟩,⟨Z1923,(R Z5404 u86 86),Z1923,Z1923⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6192,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R Z7018 u104 104),(R u65 Z440 65)⟩,⟨(R u24 Z1186 24),(R Z4895 u72 72),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2122,Z5704,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6420,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z618,Z4098,Z7177,Z618⟩,⟨Z1367,Z5038,Z1367,Z1367⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5864,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u63 Z3140 63),Z6572,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3320,(R Z6772 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z791 79),Z4626,(R Z7605 u104 104),(R u79 Z791 79)⟩,⟨(R u24 Z1617 24),(R Z5265 u96 96),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2513 49),Z6096,(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3603,Z6921,(R u65 Z225 65)⟩,⟨Z1037,(R Z4783 u72 72),Z7747,Z1037⟩,⟨(R u38 Z1940 38),(R Z5457 u96 96),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2706 49),Z6227,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z486,Z3849,Z7070,Z486⟩,⟨(R u24 Z1202 24),(R Z4926 u96 96),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 Z2149 44),(R Z5743 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,Z6464,Z2986,Z2986⟩⟩,⟨⟨Z683,Z4172,(R Z7231 u104 104),Z683⟩,⟨Z1402,Z5061,Z1402,Z1402⟩,⟨Z2339,Z5955,Z2339,Z2339⟩,⟨Z3197,Z6608,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,Z6829,(R u65 Z63 65)⟩,⟨(R u90 Z904 90),Z4672,Z7648,(R u90 Z904 90)⟩,⟨Z1782,Z5308,Z1782,Z1782⟩,⟨(R u113 Z2536 113),Z6128,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3649,Z6971,(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1079 24),(R Z4809 u72 72),(R Z7801 u104 104),(R u24 Z1079 24)⟩,⟨Z2016,Z5591,Z2016,Z2016⟩,⟨(R u38 Z2773 38),Z6262,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z512,Z3882,Z7116,Z512⟩,⟨(R u90 Z1315 90),(R Z4955 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2181,Z5827,Z2181,Z2181⟩,⟨(R u90 Z3009 90),(R Z6507 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z708,(R Z4288 u86 86),Z7266,Z708⟩,⟨(R u90 Z1435 90),Z5131,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u38 Z2359 38),Z5990,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3223,(R Z6648 u104 104),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,Z6861,(R u65 Z116 65)⟩,⟨Z960,Z4720,Z7683,Z960⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5359 u86 86),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u113 Z2573 113),Z6155,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3704,Z6993,(R u79 Z343 79)⟩,⟨Z1095,(R Z4878 u72 72),Z1095,Z1095⟩,⟨(R u38 Z2046 38),Z5639,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2837 127),Z6310,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4028 u72 72),Z7143,(R u44 Z581 44)⟩,⟨(R u90 Z1331 90),Z5001,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2236 u108 108),Z5843,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6544 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4360,(R Z7370 u104 104),(R u15 Z730 15)⟩,⟨Z1495,Z5174,Z1495,Z1495⟩,⟨Z2386,Z6024,Z2386,Z2386⟩,⟨(R u127 Z3250 127),Z6710,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3271 63),Z6744,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4532 u96 96),Z7582,(R u15 Z759 15)⟩,⟨(R u90 Z1533 90),(R Z5207 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u44 Z2465 44),Z6072,(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨(R u100 Z182 100),Z3575,Z6900,(R u100 Z182 100)⟩,⟨Z1004,(R Z4762 u72 72),Z7722,Z1004⟩,⟨(R u38 Z1928 38),(R Z5409 u86 86),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u116 (R u100 Z2683 100) 116),Z6199,(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,Z7026,(R u65 Z449 65)⟩,⟨(R u24 Z1190 24),(R Z4901 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2134,(R Z5727 u96 96),Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z6434,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4107,Z7192,(R u79 Z645 79)⟩,⟨Z1376,Z5043,Z1376,Z1376⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨(R u127 Z3154 127),Z6580,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z35,Z3327,Z6791,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4636,(R Z7614 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5286,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,Z6937,(R u65 Z233 65)⟩,⟨Z1048,(R (R (R Z4788 u72 72) u86 86) u96 96),(R Z7753 u104 104),Z1048⟩,⟨(R u38 Z1944 38),(R Z5462 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2731 113),Z6232,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z492,Z3861,Z7097,Z492⟩,⟨(R Z1256 u26 26),(R Z4937 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2153,(R Z5750 u96 96),Z2153,Z2153⟩,⟨(R Z2990 u26 26),Z6472,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z691,Z4188,Z7240,Z691⟩,⟨Z1412,(R Z5076 u86 86),Z1412,Z1412⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨Z3201,Z6622,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,Z6835,(R u65 Z67 65)⟩,⟨Z922,Z4682,Z7656,Z922⟩,⟨(R Z1788 u36 36),(R (R Z5316 u86 86) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2541,Z6134,Z2541,Z2541⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3671,(R Z6975 u104 104),(R (R Z298 u86 86) u102 102)⟩,⟨Z1083,(R Z4836 u72 72),Z7817,Z1083⟩,⟨(R Z2025 u104 104),(R Z5603 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2800 u102 102),Z6270,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3976 u72 72),(R Z7121 u104 104),(R u79 Z539 79)⟩,⟨(R u90 Z1319 90),Z4964,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2185 u108 108),Z5831,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3018,Z6520,Z3018,Z3018⟩⟩,⟨⟨Z713,(R Z4302 u86 86),(R Z7276 u104 104),Z713⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u38 Z2363 38),Z5998,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3227,Z6659,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,Z6872,(R u65 Z127 65)⟩,⟨Z967,(R Z4733 u72 72),Z7691,Z967⟩,⟨(R u38 Z1873 38),(R (R Z5366 u86 86) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2577 113),Z6164,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z366,Z3729,Z6999,Z366⟩,⟨Z1141,(R Z4882 u72 72),Z1141,Z1141⟩,⟨Z2104,Z5650,Z2104,Z2104⟩,⟨(R u127 Z2847 127),(R Z6322 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z594,(R Z4040 u72 72),Z7148,Z594⟩,⟨(R u90 Z1335 90),(R Z5008 u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2241,Z5851,Z2241,Z2241⟩,⟨Z3084,Z6548,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z741 15),Z4448,Z7422,(R u15 Z741 15)⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨(R Z2395 u102 102),Z6030,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),Z6714,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3291 127),Z6749,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R Z4542 u96 96),Z7588,(R u15 Z763 15)⟩,⟨Z1553,Z5219,Z1553,Z1553⟩,⟨(R (R Z2502 u104 104) u108 108),Z6078,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z194,Z3585,Z6906,Z194⟩,⟨(R u116 Z1011 116),(R (R Z4768 u72 72) u86 86),(R Z7734 u104 104),(R u116 Z1011 116)⟩,⟨(R u38 Z1932 38),(R Z5414 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u116 Z2688 116),(R Z6206 u104 104),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z459,Z3814,Z7040,Z459⟩,⟨(R u24 Z1194 24),(R Z4910 u96 96),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u44 Z2138 44),(R Z5732 u96 96),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2952 113),Z6448,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4113,Z7200,(R u79 Z656 79)⟩,⟨Z1389,Z5047,Z1389,Z1389⟩,⟨Z2318,Z5891,Z2318,Z2318⟩,⟨(R u127 Z3165 127),Z6598,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,(R Z6811 u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,Z7632,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5292,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z244,Z3632,Z6959,Z244⟩,⟨Z1069,(R (R Z4794 u72 72) u86 86),Z7764,Z1069⟩,⟨Z1977,Z5495,Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6246,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z498,Z3868,Z7106,Z498⟩,⟨(R u90 Z1264 90),(R Z4944 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2167,Z5818,Z2167,Z2167⟩,⟨Z2997,Z6487,Z2997,Z2997⟩⟩,⟨⟨Z696,Z4232,Z7248,Z696⟩,⟨(R Z1418 u26 26),(R Z5085 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u38 Z2350 38),Z5968,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3211,Z6627,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R Z6841 u104 104),(R u65 Z71 65)⟩,⟨Z935,Z4694,Z7665,Z935⟩,⟨(R u100 Z1797 100),(R Z5325 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2549 49),Z6140,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3682,Z6982,(R u15 Z309 15)⟩,⟨(R u24 Z1087 24),(R (R Z4853 u72 72) u96 96),(R Z7829 u104 104),(R u24 Z1087 24)⟩,⟨(R u38 Z2032 38),(R Z5607 u96 96),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6286,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z550 79),(R Z3992 u72 72),Z7127,(R u79 Z550 79)⟩,⟨(R u90 Z1323 90),Z4986,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2189,Z5835,Z2189,Z2189⟩,⟨(R u127 Z3045 127),Z6532,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z717,Z4320,Z7292,Z717⟩,⟨Z1465,(R Z5146 u96 96),Z1465,Z1465⟩,⟨Z2367,(R Z6003 u104 104),Z2367,Z2367⟩,⟨(R u63 Z3233 63),Z6670,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z6883,Z141⟩,⟨Z972,(R Z4738 u72 72),Z7697,Z972⟩,⟨Z1897,(R (R Z5371 u86 86) u96 96),Z1897,Z1897⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6170,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨Z406,Z3737,Z7003,Z406⟩,⟨(R Z1176 u88 88),(R Z4887 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2109,(R Z5661 u96 96),Z2109,Z2109⟩,⟨Z2859,Z6342,Z2859,Z2859⟩⟩,⟨⟨Z605,Z4064,(R Z7157 u104 104),Z605⟩,⟨(R u90 Z1339 90),Z5029,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u44 Z2248 44),Z5856,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u116 Z3106 116),Z6562,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u79 Z745 79),Z4464,Z7440,(R u79 Z745 79)⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨(R Z2399 u102 102),Z6038,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3258 127),Z6721,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),Z6762,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4551 u96 96),Z7596,(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5257,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),Z6087,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3595,(R Z6910 u104 104),(R u1 Z211 1)⟩,⟨Z1023,(R Z4778 u72 72),(R Z7741 u104 104),Z1023⟩,⟨(R u38 Z1936 38),(R Z5432 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6212,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩⟩,⟨⟨(R Z482 u26 26),Z3842,Z7047,(R Z482 u26 26)⟩,⟨(R u24 Z1198 24),Z4919,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2145,(R Z5738 u96 96),Z2145,Z2145⟩,⟨(R u113 Z2958 113),Z6456,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4148 u96 96),Z7219,(R u79 Z660 79)⟩,⟨Z1394,Z5053,Z1394,Z1394⟩,⟨Z2328,Z5915,Z2328,Z2328⟩,⟨Z3184,(R Z6603 u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,Z6819,(R u1 Z43 1)⟩,⟨(R Z886 u26 26),Z4658,Z7641,(R Z886 u26 26)⟩,⟨(R Z1736 u36 36),Z5299,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2532 113),Z6123,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3641,(R Z6964 u104 104),(R u38 Z262 38)⟩,⟨(R Z1074 u86 86),(R (R Z4798 u72 72) u86 86),(R Z7781 u104 104),(R Z1074 u86 86)⟩,⟨Z1998,Z5503,Z1998,Z1998⟩,⟨Z2753,Z6255,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z502 90),Z3878,Z7110,(R u90 Z502 90)⟩,⟨(R u90 Z1271 90),(R Z4949 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2171,Z5823,Z2171,Z2171⟩,⟨(R u90 Z3004 90),Z6494,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z704,(R Z4254 u86 86),Z7253,Z704⟩,⟨(R u90 Z1424 90),(R Z5116 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2355,Z5982,Z2355,Z2355⟩,⟨Z3217,(R Z6638 u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3462,Z6847,(R u1 Z92 1)⟩,⟨Z948,Z4708,(R Z7672 u104 104),Z948⟩,⟨Z1808,(R Z5349 u86 86),Z1808,Z1808⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6146,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3697,Z6986,(R u15 Z318 15)⟩,⟨(R u24 Z1091 24),(R (R Z4857 u72 72) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2039,Z5630,Z2039,Z2039⟩,⟨(R u63 Z2815 63),Z6292,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4018 u72 72),Z7131,(R u79 Z557 79)⟩,⟨(R u90 Z1327 90),(R Z4991 u96 96),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u44 Z2198 44),Z5839,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3056 127),Z6539,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z721,Z4344,Z7344,Z721⟩,⟨Z1481,Z5168,Z1481,Z1481⟩,⟨Z2378,Z6008,Z2378,Z2378⟩,⟨(R u63 Z3239 63),Z6696,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3522,Z6889,(R Z164 u36 36)⟩,⟨Z978,(R Z4747 u72 72),(R Z7705 u104 104),Z978⟩,⟨(R Z1918 u102 102),(R Z5397 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2633 113),Z6184,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3756,Z7012,(R u1 Z424 1)⟩,⟨Z1181,(R Z4891 u72 72),Z1181,Z1181⟩,⟨Z2115,Z5694,Z2115,Z2115⟩,⟨(R u116 Z2896 116),Z6410,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4080 u96 96),Z7168,(R Z614 u108 108)⟩,⟨Z1345,Z5033,Z1345,Z1345⟩,⟨(R u44 Z2255 44),Z5860,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3120 u108 108),Z6567,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z749 79),Z4500,Z7484,(R u79 Z749 79)⟩,⟨Z1515,Z5192,Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6056,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z6729,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3268 63),Z6738,(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R Z4524 u96 96),Z7577,(R u79 Z754 79)⟩,⟨(R Z1525 u26 26),(R Z5204 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6064,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u100 Z176 100),Z3560,Z6895,(R u100 Z176 100)⟩,⟨Z998,(R (R Z4757 u72 72) u96 96),(R Z7716 u104 104),Z998⟩,⟨(R u38 Z1925 38),(R Z5405 u86 86),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u116 Z2680 116),Z6194,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,(R Z7020 u104 104),(R u65 Z441 65)⟩,⟨(R u24 Z1187 24),(R Z4898 u72 72),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2130,Z5707,Z2130,Z2130⟩,⟨(R u49 Z2927 49),(R Z6423 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4100,(R Z7181 u104 104),(R u15 Z621 15)⟩,⟨Z1369,Z5039,Z1369,Z1369⟩,⟨(R u44 (R Z2266 u36 36) 44),Z5865,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3151 127),(R Z6575 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3323,Z6781,(R u65 Z31 65)⟩,⟨(R (R Z810 u72 72) u96 96),Z4628,Z7606,(R (R Z810 u72 72) u96 96)⟩,⟨Z1629,(R Z5266 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6098,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R Z6925 u104 104),(R u65 Z226 65)⟩,⟨Z1044,(R (R Z4784 u72 72) u86 86),(R Z7748 u104 104),Z1044⟩,⟨(R u38 Z1941 38),(R Z5458 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2707 49),Z6228,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3854,(R Z7075 u104 104),(R u90 Z488 90)⟩,⟨Z1235,Z4931,Z1235,Z1235⟩,⟨(R u44 Z2150 44),(R Z5747 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2987 u26 26),(R Z6467 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z688,Z4174,Z7234,Z688⟩,⟨Z1403,(R Z5062 u96 96),Z1403,Z1403⟩,⟨Z2342,Z5956,Z2342,Z2342⟩,⟨Z3198,Z6614,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,Z6830,(R u65 Z64 65)⟩,⟨(R u90 Z905 90),Z4676,Z7650,(R u90 Z905 90)⟩,⟨Z1783,Z5309,Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z6130,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3651,Z6972,(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1080 24),(R Z4810 u72 72),Z7806,(R u24 Z1080 24)⟩,⟨Z2019,Z5596,Z2019,Z2019⟩,⟨Z2775,Z6264,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z518 15),Z3883,Z7117,(R u15 Z518 15)⟩,⟨(R u90 Z1316 90),Z4960,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2182,Z5828,Z2182,Z2182⟩,⟨(R u90 Z3010 90),Z6510,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z710,(R Z4292 u86 86),Z7268,Z710⟩,⟨(R u90 Z1436 90),Z5134,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2360,Z5991,Z2360,Z2360⟩,⟨Z3224,(R Z6651 u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R Z6865 u104 104),(R u65 Z117 65)⟩,⟨Z964,Z4724,Z7688,Z964⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5360 u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u113 Z2574 113),Z6156,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3706,(R Z6994 u104 104),(R u79 Z344 79)⟩,⟨Z1096,(R Z4879 u72 72),Z1096,Z1096⟩,⟨Z2050,Z5643,Z2050,Z2050⟩,⟨(R u127 Z2840 127),Z6312,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4034 u72 72),Z7144,(R u44 Z585 44)⟩,⟨(R u90 Z1332 90),(R Z5004 u96 96),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2237 u108 108),Z5847,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6545,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z732 15),Z4364,Z7375,(R u15 Z732 15)⟩,⟨Z1496,Z5175,Z1496,Z1496⟩,⟨Z2387,Z6026,Z2387,Z2387⟩,⟨(R u127 Z3251 127),Z6711,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3272 63),Z6746,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4536 u96 96),Z7584,(R u15 Z760 15)⟩,⟨Z1536,Z5210,Z1536,Z1536⟩,⟨Z2478,(R Z6074 u104 104),Z2478,Z2478⟩⟩,⟨⟨(R u100 Z183 100),Z3578,Z6902,(R u100 Z183 100)⟩,⟨(R u116 Z1005 116),(R Z4765 u72 72),Z7728,(R u116 Z1005 116)⟩,⟨(R u38 Z1929 38),(R Z5411 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6200,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3773,Z7032,(R u65 Z450 65)⟩,⟨(R u24 Z1191 24),(R Z4902 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2135,(R Z5728 u96 96),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z6436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4108,Z7194,(R u79 Z646 79)⟩,⟨Z1381,Z5044,Z1381,Z1381⟩,⟨Z2303,Z5874,Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6586,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,Z6792,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4638,(R Z7617 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5287,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6104,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,(R Z6939 u104 104),(R u65 Z237 65)⟩,⟨Z1063,(R (R Z4791 u72 72) u86 86),Z7755,Z1063⟩,⟨(R u38 Z1945 38),(R Z5463 u96 96),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2732 113),Z6234,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3863,(R Z7100 u104 104),(R u90 Z495 90)⟩,⟨(R Z1259 u26 26),(R Z4939 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2154,(R Z5751 u96 96),Z2154,Z2154⟩,⟨(R Z2991 u26 26),Z6478,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z693,(R Z4190 u86 86),(R Z7241 u104 104),Z693⟩,⟨Z1413,(R (R Z5077 u86 86) u96 96),Z1413,Z1413⟩,⟨Z2347,Z5962,Z2347,Z2347⟩,⟨Z3203,Z6623,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3437,Z6837,(R u65 Z68 65)⟩,⟨Z925,Z4684,Z7658,Z925⟩,⟨(R Z1789 u36 36),(R Z5320 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2546 49),Z6136,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3672,Z6976,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1084,(R (R Z4838 u72 72) u96 96),(R Z7819 u104 104),Z1084⟩,⟨(R Z2027 u104 104),(R Z5604 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2801 u86 86),Z6272,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z3986 u72 72) u86 86),Z7122,(R u79 Z543 79)⟩,⟨(R u90 Z1320 90),(R Z4980 u96 96),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2186 u108 108),Z5832,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3024 63),Z6526,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z714,(R Z4304 u86 86),(R Z7277 u104 104),Z714⟩,⟨Z1452,(R Z5141 u96 96),Z1452,Z1452⟩,⟨Z2364,Z5999,Z2364,Z2364⟩,⟨Z3228,Z6660,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,Z6873,(R u65 Z128 65)⟩,⟨Z969,(R Z4734 u72 72),Z7693,Z969⟩,⟨(R u38 Z1874 38),(R (R Z5367 u86 86) u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2594,Z6166,Z2594,Z2594⟩⟩,⟨⟨(R u24 Z369 24),Z3732,Z7000,(R u24 Z369 24)⟩,⟨Z1142,(R Z4883 u72 72),Z1142,Z1142⟩,⟨Z2105,(R Z5656 u96 96),Z2105,Z2105⟩,⟨(R u127 Z2849 127),(R Z6323 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z599,(R Z4044 u72 72),Z7150,Z599⟩,⟨(R u90 Z1336 90),(R Z5009 u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u44 Z2243 44),Z5853,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3087 44),Z6554,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z742 79),Z4456,Z7434,(R u79 Z742 79)⟩,⟨Z1502,Z5180,Z1502,Z1502⟩,⟨(R Z2396 u102 102),Z6031,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3255 127),Z6718,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3292 127),Z6752,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4544 u96 96),(R Z7590 u104 104),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5236 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2503 u108 108),Z6079,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3586,Z6907,(R u1 Z200 1)⟩,⟨(R u116 Z1012 116),(R Z4769 u72 72),Z7735,(R u116 Z1012 116)⟩,⟨(R u38 Z1933 38),(R Z5415 u86 86),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u116 (R u100 Z2689 100) 116),(R Z6207 u104 104),(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩⟩,⟨⟨Z472,Z3823,Z7041,Z472⟩,⟨(R u24 Z1195 24),Z4913,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u44 Z2139 44),(R Z5735 u96 96),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),Z6450,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4116,Z7215,(R u79 Z657 79)⟩,⟨Z1390,Z5049,Z1390,Z1390⟩,⟨Z2319,Z5903,Z2319,Z2319⟩,⟨(R u127 Z3166 127),Z6599,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z6812,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4646,Z7633,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5294,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z247,Z3633,Z6960,Z247⟩,⟨(R Z1070 u86 86),(R (R Z4795 u72 72) u86 86),Z7765,(R Z1070 u86 86)⟩,⟨Z1978,Z5496,Z1978,Z1978⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3873,Z7107,(R u90 Z499 90)⟩,⟨(R u90 Z1265 90),(R Z4945 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2168,Z5819,Z2168,Z2168⟩,⟨(R u90 Z2998 90),Z6488,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z697,Z4240,Z7249,Z697⟩,⟨(R Z1420 u26 26),(R Z5087 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2351,Z5970,Z2351,Z2351⟩,⟨Z3212,Z6628,Z3212,Z3212⟩⟩⟩,⟨⟨⟨Z87,Z3456,Z6842,Z87⟩,⟨Z939,Z4696,(R Z7667 u104 104),Z939⟩,⟨(R u100 Z1798 100),(R Z5326 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2550 49),(R Z6142 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3684,Z6983,(R u15 Z314 15)⟩,⟨(R u24 Z1088 24),(R (R Z4854 u72 72) u96 96),(R Z7832 u104 104),(R u24 Z1088 24)⟩,⟨(R u38 Z2033 38),Z5626,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6287,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4000 u72 72),Z7128,(R u79 Z551 79)⟩,⟨(R u90 Z1324 90),Z4987,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2191 44),Z5836,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3049 127),Z6534,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z718,(R Z4326 u96 96),Z7331,Z718⟩,⟨Z1470,(R Z5147 u96 96),Z1470,Z1470⟩,⟨(R u38 Z2368 38),(R Z6004 u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3234 63),Z6671,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z158,Z3505,Z6884,Z158⟩,⟨Z973,(R (R Z4740 u72 72) u96 96),(R Z7698 u104 104),Z973⟩,⟨Z1911,(R (R Z5372 u86 86) u96 96),Z1911,Z1911⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6172,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u1 Z414 1),Z3738,Z7007,(R u1 Z414 1)⟩,⟨(R Z1177 u88 88),(R Z4888 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2110,(R Z5662 u96 96),Z2110,Z2110⟩,⟨(R u24 Z2875 24),Z6346,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z608,Z4072,Z7159,Z608⟩,⟨(R u90 Z1340 90),Z5030,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u44 Z2249 44),Z5857,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u116 Z3108 116),Z6563,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4472 u96 96),Z7442,(R u79 Z746 79)⟩,⟨Z1509,Z5186,Z1509,Z1509⟩,⟨(R Z2400 u102 102),Z6042,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3259 127),Z6723,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3298 127),Z6767,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),(R Z4552 u96 96),Z7597,(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5260 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),Z6088,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3596,Z6911,(R u1 Z213 1)⟩,⟨Z1025,(R Z4780 u72 72),Z7742,Z1025⟩,⟨(R u38 Z1937 38),Z5436,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6218,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩⟩,⟨⟨(R Z483 u26 26),Z3843,Z7051,(R Z483 u26 26)⟩,⟨(R u24 Z1199 24),Z4920,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2146,(R Z5739 u96 96),Z2146,Z2146⟩,⟨Z2961,Z6458,Z2961,Z2961⟩⟩,⟨⟨Z669,Z4158,(R Z7220 u104 104),Z669⟩,⟨Z1399,Z5054,Z1399,Z1399⟩,⟨Z2329,Z5931,Z2329,Z2329⟩,⟨Z3194,(R Z6604 u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,Z6821,(R u1 Z44 1)⟩,⟨Z887,Z4660,Z7644,Z887⟩,⟨(R u100 Z1753 100),Z5301,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2533 113),Z6124,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3642,Z6965,(R u38 Z263 38)⟩,⟨Z1075,(R (R Z4802 u72 72) u96 96),Z7783,Z1075⟩,⟨Z2001,Z5504,Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6256,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u90 Z504 90),Z3879,(R Z7111 u104 104),(R u90 Z504 90)⟩,⟨Z1274,(R Z4950 u86 86),Z1274,Z1274⟩,⟨Z2172,Z5824,Z2172,Z2172⟩,⟨(R u90 Z3006 90),Z6495,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z705,(R (R Z4270 u86 86) u96 96),Z7255,Z705⟩,⟨Z1428,Z5120,Z1428,Z1428⟩,⟨(R u38 Z2356 38),Z5984,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3220,(R Z6639 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R Z6849 u104 104),(R u1 Z100 1)⟩,⟨Z949,Z4710,Z7674,Z949⟩,⟨Z1817,(R Z5350 u86 86),Z1817,Z1817⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6147,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,Z6990,(R u15 Z320 15)⟩,⟨(R u24 Z1092 24),(R (R Z4858 u72 72) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2040,Z5632,Z2040,Z2040⟩,⟨(R u63 Z2824 63),Z6298,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z565,(R Z4020 u72 72),Z7133,Z565⟩,⟨(R u90 Z1328 90),Z4996,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2229,Z5840,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6540,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z722,Z4348,(R Z7355 u104 104),Z722⟩,⟨Z1482,Z5169,Z1482,Z1482⟩,⟨Z2380,Z6014,Z2380,Z2380⟩,⟨(R u63 Z3247 63),Z6698,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3553,Z6890,(R Z165 u36 36)⟩,⟨(R u24 Z981 24),(R Z4748 u72 72),Z7706,(R u24 Z981 24)⟩,⟨(R Z1919 u102 102),(R Z5399 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2634 113),Z6186,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3758,Z7014,(R u1 Z426 1)⟩,⟨(R u24 Z1183 24),(R Z4892 u72 72),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2116,Z5696,Z2116,Z2116⟩,⟨(R (R Z2909 u88 88) u104 104),Z6412,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z615 u108 108),Z4090,Z7169,(R Z615 u108 108)⟩,⟨Z1355,Z5034,Z1355,Z1355⟩,⟨(R u44 Z2258 44),Z5861,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3124,Z6568,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z750 79),Z4502,Z7568,(R u79 Z750 79)⟩,⟨Z1516,(R Z5193 u86 86),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6058,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z6730,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34860 ok34860)
