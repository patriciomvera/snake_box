import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s34954 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 7674584206371291693076) (lf 57349)) (node (lf 29139809902597) (lf 8855220867485170778140) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564855) (lf 131953878499386) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 860290894866645042) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3473785) (lf 6789203550022498926628) (lf 2885787659)) (node (lf 59926403964941) (lf 113254932578344) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765654156) (lf 138553095848026) (lf 14765654156) (lf 14765654156)) (node (lf 8121147447) (lf 1098987168514957382) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022086335799314) (lf 15033720928) (lf 7969822195638356869162) (lf 1243022086335799314)) (node (lf 92487031319406406267060242) (lf 11543150636) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9076798002144061571222) (lf 891789698409218060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 7305577260705321746440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86322065875085) (lf 138546787024912) (lf 990895279363031100) (lf 86322065875085)) (node (lf 16711688377) (lf 9298086850338686091310) (lf 16711688377) (lf 16711688377)) (node (lf 123709890961617) (lf 891817740586237988) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 9002947931467330224136) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3244369) (lf 6789203541226405904404) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 9297996768450533867548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 21744091208) (lf 119859653066816) (lf 21744091208) (lf 21744091208)) (node (lf 7449960527) (lf 1099000916571226162) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652990688889487364) (lf 10939072528) (lf 7453331372673524531236) (lf 9887652990688889487364)) (node (lf 103365704237220) (lf 102259413696552) (lf 103365704237220) (lf 103365704237220)) (node (lf 1712209) (lf 12818677855) (lf 1712209) (lf 1712209)) (node (lf 13872528070710259515448) (lf 1004418179583852624) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642899) (lf 1008892084880637968) (lf 8117396152626348228658) (lf 14429642899)) (node (lf 64325524299827) (lf 9298023798844391161900) (lf 64325524299827) (lf 64325524299827)) (node (lf 1794139) (lf 122604942622732) (lf 1794139) (lf 1794139)) (node (lf 2105583) (lf 6567788562548890320904) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 1116998268757737488) (lf 936859780415881290) (lf 8117288054694580748428)) (node (lf 138001260109979) (lf 963872580610506804) (lf 138001260109979) (lf 138001260109979)) (node (lf 13060808272824844976162) (lf 1004423674189283364) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3522845) (lf 6936714439023520940044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3244381) (lf 7305757411287486660628) (lf 9463472261)) (node (lf 3825541157) (lf 138548935098396) (lf 3825541157) (lf 3825541157)) (node (lf 963883583311200390) (lf 14362001480) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194321) (lf 122607895412792) (lf 16175194321) (lf 16175194321))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 8117504231320823922724) (lf 11745222795)) (node (lf 3154485289) (lf 589864) (lf 3154485289) (lf 3154485289)) (node (lf 16174948559) (lf 891787499385962504) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 1098993765584724050) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458889) (lf 136347495235600) (lf 9003001997752602951730) (lf 12416458889)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004403881905946644) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 6936777487219280986120) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 14630469648) (lf 1269911) (lf 1269911)) (node (lf 35738221977629) (lf 1135020364117164084) (lf 35738221977629) (lf 35738221977629)) (node (lf 893029) (lf 1004413778718703654) (lf 893029) (lf 893029)) (node (lf 3309867) (lf 6789203536828359393292) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3195245) (lf 9003001981259928535060) (lf 11208351879)) (node (lf 102816082649227) (lf 95661001654312) (lf 102816082649227) (lf 102816082649227)) (node (lf 1486237360290619402) (lf 138552290541646) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9224480056519836713138) (lf 122608163848252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 13087637548) (lf 7674674288259443916838) (lf 5570256915)) (node (lf 4362412049) (lf 1008926169741606952) (lf 4362412049) (lf 4362412049)) (node (lf 1089988771729391762) (lf 666609717040283660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9298289549712696230074) (lf 5460866824533992112136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 95662343831568) (lf 8117540271112959230008) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 9297978763947629002798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520860) (lf 105013293449236) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162371) (lf 7674692286165279014920) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 85765396955164) (lf 1319069) (lf 1319069)) (node (lf 139100906021021) (lf 1116992771199664182) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3522875) (lf 7969885229540465754124) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 90119) (lf 3375433) (lf 9002749779680795328532) (lf 90119)) (node (lf 88255274414891845003001860) (lf 864776894657495068) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362543137) (lf 9298276008120105762874) (lf 4362543137) (lf 4362543137)) (node (lf 16846250155) (lf 909824987639660594) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3219847) (lf 7969795170742057713700) (lf 10403029131)) (node (lf 4094009357) (lf 131948911951912) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300615) (lf 136355548954736) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130791) (lf 1004418179181199434) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312403) (lf 1008926174237950042) (lf 7674755355251759988778) (lf 10537312403)) (node (lf 133603213598867) (lf 1135001672419278892) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332287348809) (lf 1004413776973873164) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054572732) (lf 9002677715489687502856) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121506572230797) (lf 1116992771199516688) (lf 7969903275824812474438) (lf 121506572230797)) (node (lf 94902964506261946789871642) (lf 9150593962542034059310) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 123709622460577) (lf 909817291058266148) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457297) (lf 990866692060708872) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3277139) (lf 7969795161945964691476) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 8043645193033766928412) (lf 127005875364007) (lf 127005875364007)) (node (lf 21744091140) (lf 138551351017536) (lf 21744091140) (lf 21744091140)) (node (lf 16175194343) (lf 891813887665029176) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293049483) (lf 13086654480) (lf 8117414159328276348964) (lf 95118293049483)) (node (lf 1433647) (lf 1080966172666970152) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1004384089891045384) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130805) (lf 990906273606893648) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659209) (lf 95660598951952) (lf 8117414167024857743410) (lf 10134659209)) (node (lf 33538930286629) (lf 1008900880974020652) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139091) (lf 860277698713649172) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 7674593206973476683784) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 117653516124176) (lf 972891875969794128) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 12885426228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 1098983323445657636) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 738667311950757900) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 9002857866071852417044) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 94561490010152) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436416071) (lf 16643981384) (lf 5436416071) (lf 5436416071)) (node (lf 7852679251) (lf 1004411581171810364) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 107214061027368) (lf 8117540260117842952228) (lf 13892968591)) (node (lf 4362461225) (lf 136347495497768) (lf 4362461225) (lf 4362461225)) (node (lf 1728595) (lf 945830694914506760) (lf 1728595) (lf 1728595)) (node (lf 8255332411) (lf 118760074477656) (lf 8255332411) (lf 8255332411))) (node (node (lf 828750302433935496) (lf 864785690750451728) (lf 7969840217733447778360) (lf 828750302433935496)) (node (lf 93696104730989123407757334) (lf 837765192095268910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1004411578487455764) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 801715507710803976) (lf 8657969249) (lf 8657969249))) (node (node (lf 1237135) (lf 16912449552) (lf 1237135) (lf 1237135)) (node (lf 68723839311901) (lf 16107044916) (lf 68723839311901) (lf 68723839311901)) (node (lf 827429) (lf 945847187588923430) (lf 827429) (lf 827429)) (node (lf 3326257) (lf 801717706734059532) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 6789149506826970382372) (lf 13356032135)) (node (lf 8633913991695816810658) (lf 95662343831592) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14698537163) (lf 8265123242996786741326) (lf 14698537163) (lf 14698537163)) (node (lf 13724918087124272316468) (lf 909835982755938374) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013707411) (lf 4832264227) (lf 7969885243834116915238) (lf 12013707411)) (node (lf 11216124835161132335144) (lf 1117024657037197352) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 48934106587207) (lf 1004392886252634124) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366077) (lf 6936606350433440595976) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 1008901980485435408) (lf 7674737350748855124028) (lf 12550627467)) (node (lf 66524279136309) (lf 864786790799114286) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 1098959680724262932) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 846751503984590856) (lf 3285391) (lf 3285391))) (node (node (lf 1843361) (lf 85766739132444) (lf 1843361) (lf 1843361)) (node (lf 139100905906333) (lf 131953610063926) (lf 139100905906333) (lf 139100905906333)) (node (lf 16712081637) (lf 1004406082405629994) (lf 16712081637) (lf 16712081637)) (node (lf 3375425) (lf 936825695555420172) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 7674593213570546450452) (lf 1106053)) (node (lf 125355399856260) (lf 1008892084880834588) (lf 125355399856260) (lf 125355399856260)) (node (lf 869299194305118368) (lf 1080969471201968192) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788193594314408036) (lf 1004418177570586674) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624270987) (lf 3473789) (lf 6936804524210208047140) (lf 13624270987)) (node (lf 59927477723173) (lf 100060390408232) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912858267791) (lf 8855419057754612645974) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880247) (lf 990902981514461258) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175943) (lf 85764591550480) (lf 9002947950159027896362) (lf 3691175943)) (node (lf 1089973376418857106) (lf 7084387488397454164012) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549291054346977352) (lf 1004418175020449804) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1056863) (lf 6789140484234552836104) (lf 1056863) (lf 1056863))) (node (node (lf 121506840682645) (lf 1135009369000722448) (lf 9002947965552190685254) (lf 121506840682645)) (node (lf 103916399648939) (lf 837769590141796404) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397715736690848) (lf 945860936114782244) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3227925) (lf 6789068428839538032652) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 7305739396888977145876) (lf 2483101701)) (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 56630687948871) (lf 9150593972437638709312) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943791) (lf 1004417078461595704) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 113262784528400) (lf 7969885242734605287460) (lf 10537246853)) (node (lf 131403384971431) (lf 12885426216) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 860278797419986952) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249018101) (lf 1098992666073096272) (lf 17249018101) (lf 17249018101))) (node (node (lf 14563860617) (lf 105557411561488) (lf 891810590002561074) (lf 14563860617)) (node (lf 64325255864357) (lf 119858310889516) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 747678908379611156) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023647) (lf 6567806576947399835656) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 138546787188752) (lf 1098992666073202768) (lf 778267)) (node (lf 35738222026805) (lf 1135012667535654964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 860285396503117862) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 6789149493632830849036) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 909808495837659156) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 94562832187432) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 48933166964745) (lf 1008926169741606984) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846332147) (lf 1004417078730031164) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 105564055535656) (lf 9003001990056021557284) (lf 5435957261)) (node (lf 7583834159) (lf 14362001448) (lf 7583834159) (lf 7583834159)) (node (lf 1522279352254488594) (lf 990866691188293640) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 16980599019) (lf 1098997064119607384) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320429704) (lf 1008900880973791248) (lf 7674737348549831868472) (lf 972878685320429704)) (node (lf 101717107859607) (lf 11677368366) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1004417076045676564) (lf 15101305051) (lf 15101305051)) (node (lf 17249050849) (lf 7453313342881852227592) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826959) (lf 1008926169741606928) (lf 1826959) (lf 1826959)) (node (lf 68723570745373) (lf 1135024762163740724) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 990883183862710310) (lf 1892455) (lf 1892455)) (node (lf 3506485) (lf 7674674273965792755724) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205138888510980100) (lf 3277173) (lf 9002758795676143108132) (lf 9740205138888510980100)) (node (lf 1417261) (lf 1008901980485435432) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 119861129461846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135043461982863588) (lf 945864779774967878) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 123151745187875) (lf 9002947947960004640806) (lf 12013756563)) (node (lf 32439284441139) (lf 6862972516317008347180) (lf 32439284441139) (lf 32439284441139)) (node (lf 103367511432038939215151126) (lf 860280996711710732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672121417788) (lf 630578721870413832) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 100059182432272) (lf 7674755365147364638780) (lf 1286173)) (node (lf 35737953542185) (lf 8265006131814288850990) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 860280998322323492) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 891787500258377736) (lf 3178761) (lf 3178761))) (node (node (lf 352291) (lf 1134992876326158364) (lf 352291) (lf 352291)) (node (lf 9298023808194401632412) (lf 105565599039546) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16644882660) (lf 972882534281707562) (lf 16644882660) (lf 16644882660)) (node (lf 3522881) (lf 990868891083964428) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3440975) (lf 6789167512429386874900) (lf 1597573)) (node (lf 56628540203047) (lf 7084387479601361141788) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119008) (lf 7896134310629814681664) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788191944845590572) (lf 1004423675128807474) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3408255) (lf 8117396144929766834212) (lf 1155085)) (node (lf 95119232770189) (lf 1008906378532012072) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 9298167939321234718810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150697582724241866934) (lf 122609103372362) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237127) (lf 837755296490422288) (lf 6936804531906789441586) (lf 1237127)) (node (lf 31339638579221) (lf 105564659515436) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 990868890211549196) (lf 15101272279) (lf 15101272279)) (node (lf 909407) (lf 7969732104954111623176) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 963875879145439248) (lf 990900776921169990) (lf 121506572181645)) (node (lf 138001394393259) (lf 1008906378532012084) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 972867685841567780) (lf 876647) (lf 876647)) (node (lf 3211543) (lf 9002677717688710758412) (lf 3211543) (lf 3211543)))) (node (node (node (lf 106501) (lf 3391835) (lf 7969822183543728963604) (lf 106501)) (node (lf 22542605918217) (lf 119857237147676) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736550504451858438) (lf 1008919572671742024) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8855513644349823500462) (lf 990893079467360312) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 131954482479120) (lf 7969903257133114802212) (lf 1171471)) (node (lf 1071961176664260774) (lf 1080969471201902632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396644407632502259728) (lf 860288693024784392) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 136905641107641) (lf 990907373118521426) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563942549) (lf 117653515862032) (lf 9002947954557074407474) (lf 14563942549)) (node (lf 64325524299797) (lf 138550008840236) (lf 64325524299797) (lf 64325524299797)) (node (lf 8191345281055680184474) (lf 860285395295158292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445859000902036996286) (lf 7674611221371986198536) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319063) (lf 1080977167783411728) (lf 1319063) (lf 1319063)) (node (lf 33539064504349) (lf 123151745351732) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990819) (lf 1004406082137194534) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 9002758782482003574796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9597689991) (lf 3195235) (lf 945837292856688660) (lf 9597689991)) (node (lf 96218878664843) (lf 1008900880973791272) (lf 96218878664843) (lf 96218878664843)) (node (lf 12101460473106039095304) (lf 117661569302606) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577880243) (lf 1004421476776607804) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 1597480) (lf 765703203366191142) (lf 1204243)) (node (lf 7583670313) (lf 16643981352) (lf 7583670313) (lf 7583670313)) (node (lf 133605092909203) (lf 122604674187272) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315707) (lf 1098999263142862940) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107144219) (lf 95661001654288) (lf 7969903268128231079992) (lf 6107144219)) (node (lf 7010591510958326464662) (lf 1135002771930906670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766813) (lf 972858889748545556) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249018049) (lf 828737105475076104) (lf 17249018049) (lf 17249018049))) (node (node (lf 6509830173) (lf 1117024657037197328) (lf 6509830173) (lf 6509830173)) (node (lf 106115557187741) (lf 105565330604086) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892551) (lf 122606687453222) (lf 1892551) (lf 1892551)) (node (lf 3277113) (lf 7674692288364302270476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9195012228) (lf 3375481) (lf 7674611236765148987428) (lf 9195012228)) (node (lf 7315234859) (lf 100059182432296) (lf 7315234859) (lf 7315234859)) (node (lf 14832771213) (lf 138552827412566) (lf 14832771213) (lf 14832771213)) (node (lf 138554908754148) (lf 990900776048754758) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004465171) (lf 13826023502) (lf 801734199408476202) (lf 29139004465171)) (node (lf 63225878470707) (lf 819749693805723692) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441649815) (lf 860288693293219852) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067049149) (lf 6272559592575707807752) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 426000) (lf 9002947960054632546364) (lf 51131384569877)) (node (lf 11511056563710617616424) (lf 11677532206) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 106390194929471084095537232) (lf 860288694903832612) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293449) (lf 909801898767892488) (lf 3293449) (lf 3293449))) (node (node (lf 1400995) (lf 8043555121041219354652) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 1008908577555415098) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 1098971775352168490) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 6567779561946705330196) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7969732111551181389844) (lf 90117)) (node (lf 88253503491431971867082756) (lf 9297942725255005323292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564847) (lf 138550948364346) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 1004406082942500914) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3506553) (lf 6936777502612443775012) (lf 5033271307)) (node (lf 4094009381) (lf 426024) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 1099000917913403462) (lf 7986798647) (lf 7986798647))) (node (node (lf 1243022085866012676) (lf 15033983072) (lf 7674692304856976687146) (lf 1243022085866012676)) (node (lf 102816619585683) (lf 963864884029063212) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 1004411577950584844) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606975708) (lf 7674512142180183867400) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914386186389) (lf 864791188308672528) (lf 9003002003250161090620) (lf 103914386186389)) (node (lf 136352328261814) (lf 117659421818926) (lf 136352328261814) (lf 136352328261814)) (node (lf 141302345474265) (lf 891802892548751396) (lf 141302345474265) (lf 141302345474265)) (node (lf 3260685) (lf 8117540244724680163336) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3162451) (lf 6936777493816350752788) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 864776895194464284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 21743861764) (lf 123158187999296) (lf 21743861764) (lf 21743861764)) (node (lf 7449927727) (lf 860290895269298232) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605194) (lf 13086556176) (lf 7674692301558441803812) (lf 9887652997286160605194)) (node (lf 95119165653132) (lf 927843783054671912) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412361) (lf 630578720997998600) (lf 53331750412361) (lf 53331750412361)) (node (lf 113643749955258445950812216) (lf 972891881539829840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 1080949679992307728) (lf 9002839868166017318962) (lf 12282159239)) (node (lf 29140480991253) (lf 927836086473392172) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 1098983321835044876) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 6789149491433807593480) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 1135012667535654928) (lf 9002947967751213940810) (lf 8117414157133615939732)) (node (lf 138001260044443) (lf 1008908577555300404) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 105014367191076) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7305649320498383061004) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3277149) (lf 7674692292762348781588) (lf 10000343173)) (node (lf 2751766537) (lf 9298167905236374257692) (lf 2751766537) (lf 2751766537)) (node (lf 1035941177349128326) (lf 14630469704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952529) (lf 1098979471933562936) (lf 17248952529) (lf 17248952529))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 936838889694953508) (lf 13892706443)) (node (lf 4362461229) (lf 117653516124200) (lf 4362461229) (lf 4362461229)) (node (lf 132506252353743) (lf 1004411577682149384) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056315) (lf 1099000918718709842) (lf 2056315) (lf 2056315))) (node (node (lf 14563942537) (lf 138546786926608) (lf 1098976173398786098) (lf 14563942537)) (node (lf 31339772796967) (lf 9150593961442522431532) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057755) (lf 860290892853379092) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 7305712368694143107080) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269903) (lf 15033171984) (lf 1269903) (lf 1269903)) (node (lf 68723839311925) (lf 14362001460) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 936839988334166054) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 7305712370893166362636) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1098959680724369428) (lf 13355835527)) (node (lf 129205167055019) (lf 819750793317302312) (lf 129205167055019) (lf 129205167055019)) (node (lf 1486246156383641610) (lf 8043744299713359953998) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2007157) (lf 1098983325056270396) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 11678277678) (lf 7969822193439333613606) (lf 5570453523)) (node (lf 7583834153) (lf 1080987063388209192) (lf 7583834153) (lf 7583834153)) (node (lf 1089990970752647314) (lf 1004384090159480844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 6051162634893771505672) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 927837185984806928) (lf 972878681830260792) (lf 14698127515)) (node (lf 1515577) (lf 102266258800686) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 81371108990996) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7748479262460251439112) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 819740897712603164) (lf 12953329821) (lf 12953329821)) (node (lf 106115557073053) (lf 117659958689846) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577781927) (lf 1004400584847409194) (lf 16577781927) (lf 16577781927)) (node (lf 3244349) (lf 891789699281633292) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 155655) (lf 3457353) (lf 6567788569145960087572) (lf 155655)) (node (lf 88255274414894044026257412) (lf 85766739230748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575993) (lf 927847081589669952) (lf 8657575993) (lf 8657575993)) (node (lf 15772246187) (lf 1004413779524010034) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3375485) (lf 8117369123332002562084) (lf 11476770955)) (node (lf 7315365933) (lf 138546787024936) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967755) (lf 138554572243056) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130775) (lf 972888583004946506) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 1008926176385433690) (lf 7969930282029413957674) (lf 10537312389)) (node (lf 837769598262853778) (lf 7084369473998944649260) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769431) (lf 936825694683004940) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609204125884) (lf 6125057697579801018376) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730843) (lf 864793387331960848) (lf 7969930297422576746566) (lf 121508719730843)) (node (lf 94905178124558541550665770) (lf 9298167915131978907694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9445746397716005191888) (lf 1004413778584485924) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3490065) (lf 9003001974662858768392) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3359063) (lf 801722104780570644) (lf 1089541)) (node (lf 819750800901554310) (lf 8265006121918684200988) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630279) (lf 9150548936441364922432) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246859) (lf 107214597963792) (lf 846766897147379748) (lf 10537246859)) (node (lf 3154468903) (lf 1116994970222805032) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412305) (lf 860277697908342792) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905775554777) (lf 1004423677142073424) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12416376981) (lf 3489988624) (lf 846774593728774194) (lf 12416376981)) (node (lf 33538930286613) (lf 1080958476085690412) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 738671709124853780) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 7969741112153366380552) (lf 2056415) (lf 2056415))) (node (node (lf 270359) (lf 123151745351696) (lf 9002983999846767853648) (lf 270359)) (node (lf 9224227824150619963546) (lf 981890277923356724) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 1098968476817285156) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 9002749775282748817420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 7674737328758622568468) (lf 11074183301)) (node (lf 1400875) (lf 819749693805658152) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 16912449608) (lf 5973286983) (lf 5973286983)) (node (lf 7852679219) (lf 909830485197799484) (lf 7852679219) (lf 7852679219))) (node (node (lf 927837190347636870) (lf 3489988643) (lf 972867686713983012) (lf 927837190347636870)) (node (lf 3154452497) (lf 138546787188776) (lf 3154452497) (lf 3154452497)) (node (lf 1522279352254513235) (lf 1004418174752014344) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 8255266875) (lf 118754504335448) (lf 8255266875) (lf 8255266875))) (node (node (lf 972865490509791368) (lf 94562832187408) (lf 8117414170323392626744) (lf 972865490509791368)) (node (lf 101717107957927) (lf 864786790262145070) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067610) (lf 909808494965243924) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8657838145) (lf 9002812823478508863496) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564823) (lf 981902372551442448) (lf 1564823) (lf 1564823)) (node (lf 33538661785629) (lf 16643981364) (lf 33538661785629) (lf 33538661785629)) (node (lf 2007269) (lf 1004418176765280294) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 9002812825677532119052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3285391) (lf 7674593222366639472676) (lf 1122313)) (node (lf 8633859947400709554314) (lf 927837185984806952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772278987) (lf 8855446074954330406990) (lf 15772278987) (lf 15772278987)) (node (lf 13724936101522781798452) (lf 1004413780866187334) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161191059) (lf 13086818356) (lf 891803992932794406) (lf 14161191059)) (node (lf 11216124825265393434640) (lf 1135039055815114792) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 65426781003847) (lf 860278797688422412) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329235005) (lf 7453115184498247565320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 1080959575597105168) (lf 7969885255928744820796) (lf 14698111115)) (node (lf 35737953558569) (lf 7600923345159537033262) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 9002857859474782650376) (lf 3293443) (lf 3293443))) (node (node (lf 15101075617) (lf 10469310492) (lf 15101075617) (lf 15101075617)) (node (lf 864795044787617948) (lf 138550679928886) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 136355549855972) (lf 1004411579963850794) (lf 136355549855972) (lf 136355549855972)) (node (lf 3408193) (lf 9002947933666353479692) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3260747) (lf 747678909252026388) (lf 1138821)) (node (lf 1026915284114751620) (lf 1080949679992504348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620231151800) (lf 1116998268757803072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 110016824881924623630630956) (lf 972882534818578482) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 3506557) (lf 7305739405685070168100) (lf 11476885643)) (node (lf 59926403915789) (lf 927841584031383592) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717255) (lf 8855446079352376918102) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 990902975072010314) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838921751) (lf 774704900767711248) (lf 972870985248866346) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 102266124582956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486510664) (lf 972882532268441612) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 1007735) (lf 6936714436824497684488) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638221) (lf 105557948629008) (lf 8117540278809540624454) (lf 103914654638221)) (node (lf 103916399648923) (lf 864791188308672564) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 945846088077295652) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 6936642381429482881036) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73733) (lf 3178841) (lf 7453313349478921994260) (lf 73733)) (node (lf 8486322024707295297670) (lf 1116978477548503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504854519879) (lf 9298167925027583557696) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 16040911055) (lf 1004418177973239864) (lf 16040911055) (lf 16040911055))) (node (node (lf 11610988677) (lf 1597456) (lf 891802893421166628) (lf 11610988677)) (node (lf 131403384971407) (lf 963875879145439272) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843385361) (lf 747672311309844488) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303956283609) (lf 1099000918584492112) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14564139159) (lf 4832165904) (lf 9002902918560800620594) (lf 14564139159)) (node (lf 64325255864341) (lf 123156845821996) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 1004393986301149204) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023615) (lf 6789167505832317108232) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 13825064976) (lf 990910672525819992) (lf 188431)) (node (lf 35738222026797) (lf 589876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1004400584578973734) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 9002920916466635718676) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 927836086473162792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973352521) (lf 1080987063388209224) (lf 5973352521) (lf 5973352521)) (node (lf 16443662547) (lf 1004418178241675324) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214731785) (lf 13086818344) (lf 1098968476817391652) (lf 2214731785)) (node (lf 7583686673) (lf 14630469672) (lf 7583686673) (lf 7583686673)) (node (lf 12470512453668972421138) (lf 1004423672310235144) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16980599003) (lf 1099000919121363032) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878685320413320) (lf 1080958476085461008) (lf 7969885253729721565240) (lf 972878685320413320)) (node (lf 135802102669479) (lf 963865983540690990) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218715) (lf 945837291984273428) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050817) (lf 7674674271766769500168) (lf 17249050817) (lf 17249050817))) (node (node (lf 8191210140627507527822) (lf 1080987063388209168) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 95509714816837451367415836) (lf 1008926169741606964) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6912794663) (lf 1004423674323501094) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 7969822179145682452492) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 6567806592340562624548) (lf 79791760605864921497911300)) (node (lf 3020251173) (lf 1080959575597105192) (lf 3020251173) (lf 3020251173)) (node (lf 14832771275) (lf 123159664394326) (lf 14832771275) (lf 14832771275)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 13087801408) (lf 972868786225610790) (lf 14161240211)) (node (lf 30240126951443) (lf 7084333445201925619756) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 1004396184787566604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792886373586534460) (lf 9002641686692668473352) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143888187405) (lf 105557411659792) (lf 7969930291925018607676) (lf 18143888187405)) (node (lf 66524816023605) (lf 8855301942174068244526) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 1004396186398179364) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 9002902895471056437256) (lf 3211529) (lf 3211529))) (node (node (lf 417827) (lf 774704901304713244) (lf 417827) (lf 417827)) (node (lf 1135012671898615964) (lf 8265006138411358617658) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 16644964582) (lf 990885382885965866) (lf 16644964582) (lf 16644964582)) (node (lf 3547567) (lf 1098955282677858316) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 6936741465019331723284) (lf 1138823)) (node (lf 56628003266567) (lf 837755297430192156) (lf 56628003266567) (lf 56628003266567)) (node (lf 1630403) (lf 8265069192104676802624) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 105015306715186) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 3441023) (lf 828752498637864996) (lf 15944059559947)) (node (lf 103915460059277) (lf 1080963973643681832) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092566125297806) (lf 122606552866852) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2039929) (lf 1098989367538212938) (lf 2039929) (lf 2039929))) (node (node (lf 1499287) (lf 864776894657298448) (lf 7305739413381651562546) (lf 1499287)) (node (lf 64325255864371) (lf 8265006130714777223212) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885015) (lf 1004423672578670604) (lf 16711885015) (lf 16711885015)) (node (lf 115457138689183988937637950) (lf 8117306057544056471560) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 981890277923356688) (lf 9003002008747719229510) (lf 121508719730837)) (node (lf 138001394393243) (lf 1135007169977434164) (lf 138001394393243) (lf 138001394393243)) (node (lf 942183) (lf 1004421475165995044) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 6272631652368769122316) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8117396136133673811988) (lf 2483200005)) (node (lf 3825541159) (lf 123155772080156) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504854511622) (lf 1080977167783411784) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1974385) (lf 1004423675531460664) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 10940022812) (lf 909817291930681380) (lf 3154255887)) (node (lf 1071961176664260750) (lf 1116998268757737512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716465226540187664) (lf 1004403881100640264) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018073) (lf 115455969452114) (lf 17249018073) (lf 17249018073))) (node (node (lf 12416360585) (lf 119852807553040) (lf 972875383295377458) (lf 12416360585)) (node (lf 64324987297813) (lf 8265105209906579554348) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 1004400583371014164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 765686710691774472) (lf 2105473) (lf 2105473))) (node (node (lf 1319055) (lf 1117005965339246608) (lf 1319055) (lf 1319055)) (node (lf 68723570860085) (lf 138546787188788) (lf 68723570860085) (lf 68723570860085)) (node (lf 8929278100447367282850) (lf 891803992060379174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 6567806579146423091212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 972858890620960788) (lf 10134560903)) (node (lf 129204361732267) (lf 1080958476085461032) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 119860592590926) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 990895278490615868) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 117660831105064) (lf 9002812839971183280166) (lf 3422724115)) (node (lf 4362444817) (lf 16912449576) (lf 4362444817) (lf 4362444817)) (node (lf 133605361344659) (lf 1098953083654496264) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250203) (lf 134153237332076) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 819750793317302288) (lf 7969930289725995352120) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 7084369475098456277038) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1004421474092253204) (lf 16980386013) (lf 16980386013)) (node (lf 17248952545) (lf 9002839845076273135624) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346513) (lf 1135039055815114768) (lf 4362346513) (lf 4362346513)) (node (lf 139101174472891) (lf 9150449851752004452406) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892519) (lf 1098983323579875366) (lf 1892519) (lf 1892519)) (node (lf 3359035) (lf 8117414146134136815628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3408249) (lf 7969759141945038684196) (lf 1138699)) (node (lf 24741897609229) (lf 102258474123304) (lf 24741897609229) (lf 24741897609229)) (node (lf 14765654218) (lf 123159932829786) (lf 14765654218) (lf 14765654218)) (node (lf 138555110105316) (lf 1004423676470984774) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 29139004465157) (lf 14362001443) (lf 9002812842170206535722) (lf 29139004465157)) (node (lf 92484965266054652776169490) (lf 837764092583641132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 1004403881369075724) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719069) (lf 6567707497755597504520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 117653515960336) (lf 8117540273311982485564) (lf 51131384569869)) (node (lf 12953526455) (lf 1008901980485648430) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 1004403882979688484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 7969930263337716285448) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9297933718055750565916) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 1135009369000837178) (lf 516143) (lf 516143)) (node (lf 8255283307) (lf 1099000916034355242) (lf 8255283307) (lf 8255283307)) (node (lf 3260741) (lf 6789140490831622602772) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8117306064141126238228) (lf 155653)) (node (lf 88255274414894044227608610) (lf 819740897712701468) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 8265123232001670463546) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 891810589130145842) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3539321) (lf 7305712384087305895972) (lf 5033517067)) (node (lf 3020201997) (lf 117653515960360) (lf 3020201997) (lf 3020201997)) (node (lf 44535523139655) (lf 136354475212896) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 936859779543466058) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 16107724912) (lf 846770195682263082) (lf 10182836931262867980292)) (node (lf 133603213631667) (lf 981879282806980652) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 909832137485139980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975676) (lf 8117233999950018412552) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506572230805) (lf 12214255632) (lf 1098981670956924988) (lf 121506572230805)) (node (lf 1531963) (lf 123156980039726) (lf 1531963) (lf 1531963)) (node (lf 141302345474209) (lf 1004411579561197604) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293453) (lf 972852293551194120) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3195219) (lf 7305712375291212873748) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 7600923335263932383260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 178127595175940) (lf 131954281152576) (lf 178127595175940) (lf 178127595175940)) (node (lf 7449731119) (lf 1004406083345154104) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 94568939094032) (lf 7748479277853414228004) (lf 9887652997285959254020)) (node (lf 103365704237196) (lf 12482723880) (lf 103365704237196) (lf 103365704237196)) (node (lf 62127843434569) (lf 1004379691844468744) (lf 62127843434569) (lf 62127843434569)) (node (lf 13872528070710259286072) (lf 972891875097378896) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14429642887) (lf 1134992876326060048) (lf 7674692309255023198258) (lf 14429642887)) (node (lf 64324987412517) (lf 11543314476) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357895706) (lf 1098955282677751820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 6936723444023752441864) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 113254932742160) (lf 8117513262709334491216) (lf 8117414157133615939724)) (node (lf 7010609527555859234970) (lf 1135009369000722484) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 90167202013220) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7674584201973245181964) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342685) (lf 7969840197942238478356) (lf 11074084997)) (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 15033172040) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663541456) (lf 1099000916973879352) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 11745222791) (lf 94568939094056) (lf 9002947946860493013028) (lf 11745222791)) (node (lf 3154485265) (lf 123151745351720) (lf 3154485265) (lf 3154485265)) (node (lf 16175079633) (lf 909801897895477256) (lf 16175079633) (lf 16175079633)) (node (lf 8389615707) (lf 990910678095855704) (lf 8389615707) (lf 8389615707))) (node (node (lf 14564139169) (lf 783720896249823248) (lf 7305757431078695960632) (lf 14564139169)) (node (lf 30239992635415) (lf 9298167914032467279916) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 1004406080929234964) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 7674647250169005228040) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564827) (lf 16107044880) (lf 1564827) (lf 1564827)) (node (lf 35738221912093) (lf 14630469684) (lf 35738221912093) (lf 35738221912093)) (node (lf 958565) (lf 1004417077253636134) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 7674647252368028483596) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3260781) (lf 6272640672762163413028) (lf 11208417415)) (node (lf 129205167022219) (lf 837765192095219752) (lf 129205167022219) (lf 129205167022219)) (node (lf 1486246157188947978) (lf 8265105228598277226574) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 68727597867061) (lf 1098981670956818492) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 828753598149492774) (lf 10134659219)) (node (lf 7583637521) (lf 1117015860944044072) (lf 7583637521) (lf 7583637521)) (node (lf 8929206034056095482002) (lf 860277698176778252) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926889558125) (lf 6567671468958578475016) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 11677319184) (lf 9002983986652628320312) (lf 12550627475)) (node (lf 35737953558581) (lf 8264979110216524578862) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 122605479493652) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 7969840191345168711688) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 837755296490520604) (lf 15100813469) (lf 15100813469)) (node (lf 139101174472877) (lf 119858981978166) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503777959) (lf 860288695306485802) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 7748569336651822268428) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 6789149498030877360148) (lf 155659)) (node (lf 94569074278532) (lf 10469408796) (lf 94569074278532) (lf 94569074278532)) (node (lf 96718788228421268288241696) (lf 12885491776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1126030764498567338) (lf 936846585403932722) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624254603) (lf 3391869) (lf 801730900873592868) (lf 13624254603)) (node (lf 7315234829) (lf 837769590141796392) (lf 7315234829) (lf 7315234829)) (node (lf 114912858300559) (lf 138555109113976) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130743) (lf 972888576562495562) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1135026965952036954) (lf 8117504234619358806058) (lf 85771907383428)) (node (lf 1089973376620322978) (lf 100067101294636) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 66526426882121) (lf 945860934504169484) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 6272631650169745866760) (lf 1056891) (lf 1056891))) (node (node (lf 88521223348365) (lf 12482723856) (lf 8117504250012521594950) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 9150666020136072118318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9445746397716005191840) (lf 936838888822538276) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 1098953083654602760) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3424599) (lf 9002812830075578630164) (lf 872488965)) (node (lf 1035927981531652258) (lf 8855301932278463594524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 47834058006599) (lf 8265123235300205346880) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194287) (lf 909828286174543928) (lf 16175194287) (lf 16175194287))) (node (node (lf 11610988683) (lf 105564055535632) (lf 9002857874867945439268) (lf 11610988683)) (node (lf 91277957943849737030778894) (lf 105557948629032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843434513) (lf 738665112055087112) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712130777) (lf 114356457824336) (lf 16712130777) (lf 16712130777))) (node (node (lf 14563860629) (lf 100059182333968) (lf 9002857882564526833714) (lf 14563860629)) (node (lf 64325524332597) (lf 1116987273641525292) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 1004392886789505044) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 747672312182259720) (lf 2056383) (lf 2056383))) (node (node (lf 778273) (lf 131948912115728) (lf 990906274479308880) (lf 778273)) (node (lf 9224227823600260169882) (lf 1008911876090232884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 1099000915631702052) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 6272640659568023879692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 738671712145571973) (lf 3440993) (lf 891794097328144404) (lf 738671712145571973)) (node (lf 32438747504683) (lf 837764092583575592) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899528713) (lf 981902372551442504) (lf 4899528713) (lf 4899528713)) (node (lf 7718199347) (lf 1004413780195098684) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 100059182333987) (lf 9002983975657512042532) (lf 1140957193)) (node (lf 7583686697) (lf 1008919572671741992) (lf 7583686697) (lf 7583686697)) (node (lf 1522266157846519826) (lf 972852292678778888) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 8255135803) (lf 122610042896472) (lf 8255135803) (lf 8255135803))) (node (node (lf 972878685320429716) (lf 927836086473162768) (lf 846777892263657528) (lf 972878685320429716)) (node (lf 101717107957911) (lf 95662343880750) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567305453124927516) (lf 1004413777510744084) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 17249050873) (lf 6936804508817045258248) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826967) (lf 1008923970718318608) (lf 1826967) (lf 1826967)) (node (lf 68723570810925) (lf 16912449588) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876133) (lf 972868785353195558) (lf 1876133) (lf 1876133)) (node (lf 3309875) (lf 6936804511016068513804) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 7969741127546529169444) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 11677319208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893197963) (lf 9150593980134220103758) (lf 13893197963) (lf 13893197963)) (node (lf 139104933028083) (lf 936857580520210502) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 1597492) (lf 7969930279830390702118) (lf 12013723795)) (node (lf 11216124835161132335120) (lf 1135043453861691432) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 47834326425623) (lf 747674510333100044) (lf 47834326425623) (lf 47834326425623)) (node (lf 68726792364093) (lf 7674476113383164837896) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 1116988373152940048) (lf 8117459208518689669180) (lf 14698373275)) (node (lf 66524816023607) (lf 105564793733166) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 860278799299035172) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 7674737322161552801800) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 1080949679992406044) (lf 303139) (lf 303139)) (node (lf 1135012671898730668) (lf 864793387868880954) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 136355549855972) (lf 1004413778987139114) (lf 136355549855972) (lf 136355549855972)) (node (lf 3440961) (lf 972854492574449676) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 9002758786880050085908) (lf 1204357)) (node (lf 1368103) (lf 1134992876326256668) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545760) (lf 1135012667535720512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429734148749317144620) (lf 1004421476105519154) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3359103) (lf 7674674287159932289060) (lf 13624369291)) (node (lf 59927477723149) (lf 12214255656) (lf 59927477723149) (lf 59927477723149)) (node (lf 113813078204559) (lf 8855446081551400173658) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 1004423676739420234) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 783712100156669968) (lf 990885383758381098) (lf 10256777044238822162438)) (node (lf 33538930286643) (lf 9297996777246626889772) (lf 33538930286643) (lf 33538930286643)) (node (lf 1549304248956297288) (lf 972854491702034444) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1007711) (lf 7305649318299359805448) (lf 1007711) (lf 1007711))) (node (node (lf 121508719763613) (lf 927847081589604368) (lf 972886378411655238) (lf 121508719763613)) (node (lf 138001394393267) (lf 12214255668) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 1004418176631062564) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 7674512144379207122956) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 7674674278363839266836) (lf 1409392645)) (node (lf 2751782949) (lf 1134992876326420508) (lf 2751782949) (lf 2751782949)) (node (lf 12027664488512367419398) (lf 9298276011418640646208) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 16040911023) (lf 972882535221231672) (lf 16040911023) (lf 16040911023))) (node (node (lf 11611119757) (lf 117660831105040) (lf 9002902910864219226148) (lf 11611119757)) (node (lf 131403384938639) (lf 981890277923356712) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1004393985495842824) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114393) (lf 972892981051457618) (lf 16712114393) (lf 16712114393))) (node (node (lf 10805747849) (lf 113254932480016) (lf 9002920932959310135346) (lf 10805747849)) (node (lf 33538661720085) (lf 131952938975276) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 860280997248581652) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 6936741458422261956616) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 963883575726948368) (lf 1098997064119713880) (lf 86441664369572614215221262)) (node (lf 35738222026781) (lf 117653516124212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 860288695038050342) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 7674593209172499939340) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 936830093601931284) (lf 2617434119)) (node (lf 90068884532266470469812234) (lf 11543085096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436416009) (lf 1117015860944044104) (lf 5436416009) (lf 5436416009)) (node (lf 16443662515) (lf 972882535489667132) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 113262784528424) (lf 6789167522324991524902) (lf 5435957257)) (node (lf 4362444841) (lf 15033172008) (lf 4362444841) (lf 4362444841)) (node (lf 133605361377491) (lf 105012488142856) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980598971) (lf 120953527591004) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 1116987273641295888) (lf 891813888537444408) (lf 1269787)) (node (lf 100617327796375) (lf 1008901980485484590) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 1004418175557320724) (lf 16980353243) (lf 16980353243)) (node (lf 17249018097) (lf 7969822176946659196936) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830097) (lf 1117015860944044048) (lf 2214830097) (lf 2214830097)) (node (lf 95509714830349899516968988) (lf 1135030259721961524) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1958119) (lf 105014501408806) (lf 1958119) (lf 1958119)) (node (lf 3424567) (lf 828739304498331660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3342709) (lf 6936741473815424745508) (lf 9740205152082650513412)) (node (lf 4094009387) (lf 1116988373152940072) (lf 4094009387) (lf 4094009387)) (node (lf 14027415693) (lf 131955757547606) (lf 14027415693) (lf 14027415693)) (node (lf 138555110105330) (lf 972886377539240006) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161436819) (lf 1597512) (lf 990883184735125542) (lf 14161436819)) (node (lf 32439150206995) (lf 95669054717996) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748167) (lf 860285394758287372) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245789) (lf 6051198663690790535176) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 33537050976269) (lf 4832264208) (lf 8117504244514963456060) (lf 33537050976269)) (node (lf 66524279119913) (lf 9150449847353957941294) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 860285396368900132) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 7674755336560062316552) (lf 3227913) (lf 3227913))) (node (node (lf 1351843) (lf 7084324429206577840156) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 9150449853951027707962) (lf 532543) (lf 532543)) (node (lf 16644964580) (lf 1004423674591936554) (lf 16644964580) (lf 16644964580)) (node (lf 3178821) (lf 6125057704176870785044) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 765693307761541140) (lf 1204359)) (node (lf 56628540137479) (lf 8264979100320919928860) (lf 56628540137479) (lf 56628540137479)) (node (lf 1663171) (lf 9298086860234290741312) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 122607492759602) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 3506559) (lf 9002839860469435924516) (lf 24740957921293)) (node (lf 103915460010125) (lf 1116992771199516712) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 115461539487826) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1761431) (lf 85766739034128) (lf 7674674294856513683506) (lf 1761431)) (node (lf 33538661834789) (lf 8855301941074556616748) (lf 33538661834789) (lf 33538661834789)) (node (lf 16711950553) (lf 105012756578316) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 738665112927502344) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 1008911876090232848) (lf 1098987168515063878) (lf 121508719730829)) (node (lf 102816351084699) (lf 102259413696564) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 990896932388569124) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 6567779557548658819084) (lf 3391773) (lf 3391773)))) (node (node (node (lf 172037) (lf 3539291) (lf 828743702544842772) (lf 172037)) (node (lf 2751782921) (lf 131951865233436) (lf 2751782921) (lf 2751782921)) (node (lf 127008023109831) (lf 1117005965339246664) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194641) (lf 105015709368376) (lf 7584194641) (lf 7584194641))) (node (node (lf 5301739535) (lf 13087506460) (lf 7748569349845961801764) (lf 5301739535)) (node (lf 1071961176664227982) (lf 1135012667535654952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078722576) (lf 846751500964691976) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17249018041) (lf 122609640243282) (lf 17249018041) (lf 17249018041))) (node (node (lf 14563844233) (lf 123151745089552) (lf 9002983983354093436978) (lf 14563844233)) (node (lf 93089501971846011145191444) (lf 9150548925446248644652) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956933029609626) (lf 828743699524943892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067577) (lf 9002776794681489833992) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564833) (lf 1135020364117164048) (lf 1564833) (lf 1564833)) (node (lf 68723570860061) (lf 13825065012) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 1004411579695415334) (lf 1876069) (lf 1876069)) (node (lf 3506473) (lf 7674611223571009454092) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208302727) (lf 3342691) (lf 9002983966861419020308) (lf 11208302727)) (node (lf 102815948431499) (lf 1116987273641295912) (lf 102815948431499) (lf 102815948431499)) (node (lf 58829979639883) (lf 123159127523406) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 105015977803836) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 123158389325864) (lf 6936804525309719674918) (lf 5570207763)) (node (lf 7583834157) (lf 1008923970718318632) (lf 7583834157) (lf 7583834157)) (node (lf 1089990970954113218) (lf 1099000913752653832) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846250171) (lf 134148204101727) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 837765192095219728) (lf 936849884811231288) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 100067235512366) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 990873288258060308) (lf 15101304989) (lf 15101304989)) (node (lf 17248952513) (lf 7305757404690416893960) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830161) (lf 774704900767809564) (lf 6509830161) (lf 6509830161)) (node (lf 103916399599773) (lf 12214403126) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911047) (lf 1098969576328912934) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 846753703007846412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1006739467) (lf 3424633) (lf 765702103854563364) (lf 1006739467)) (node (lf 59926403964965) (lf 105557411659816) (lf 59926403964965) (lf 59926403964965)) (node (lf 13960298636) (lf 131956025983066) (lf 13960298636) (lf 13960298636)) (node (lf 2023543) (lf 108858899685446) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 14362894422) (lf 7453313361573549899818) (lf 10182836931262867980292)) (node (lf 92487031301390908245950482) (lf 864785690750517292) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 846753702135431180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719037) (lf 6789068426640514777096) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736280084) (lf 123151745187856) (lf 972880880853516348) (lf 85837127663781805736280084)) (node (lf 136902151184567) (lf 1116988373153153070) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 860290893927120932) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178765) (lf 8117504215927661133832) (lf 3178765) (lf 3178765))) (node (node (lf 1351717) (lf 783712100559470620) (lf 1351717) (lf 1351717)) (node (lf 1581247) (lf 119859250413626) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 860288695843356722) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 6936714443421567451156) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 738671709997269012) (lf 286725)) (node (lf 88255274378863047984037892) (lf 837755296490618908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575929) (lf 9298167921729048674362) (lf 4362575929) (lf 4362575929)) (node (lf 16846250187) (lf 1004411580500721714) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3187075) (lf 7674647265562168016932) (lf 9597722763)) (node (lf 7315234853) (lf 123151745187880) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 138553498501216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130803) (lf 945866978798223434) (lf 16712130803) (lf 16712130803))) (node (node (lf 1243022086335799300) (lf 16644595832) (lf 7674737340853250474026) (lf 1243022086335799300)) (node (lf 133602945163411) (lf 1008900880973856812) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 909804096918732812) (lf 1777753) (lf 1777753)) (node (lf 1153060609606779068) (lf 666607518889443336) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186381) (lf 1080963973643681808) (lf 7674755370644922777670) (lf 103914386186381)) (node (lf 33539064487979) (lf 131953073193006) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345441489) (lf 909832139095752740) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326221) (lf 9002983960264349253640) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3227987) (lf 7674647256766074994708) (lf 1597587)) (node (lf 100617059360903) (lf 105563585773596) (lf 100617059360903) (lf 100617059360903)) (node (lf 178127595175940) (lf 136352327729216) (lf 178127595175940) (lf 178127595175940)) (node (lf 16175194347) (lf 891817741928415288) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887652997286160605188) (lf 107214061027344) (lf 7969840206738331500580) (lf 9887652997286160605188)) (node (lf 103365704188044) (lf 1008908577555300392) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523123217) (lf 666607518017028104) (lf 44535523123217) (lf 44535523123217)) (node (lf 13872528070710125068344) (lf 1004421478118785104) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14429905047) (lf 94560953106448) (lf 7969840214434912895026) (lf 14429905047)) (node (lf 64324987412501) (lf 963864884029227052) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 1099000914021089292) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 589840) (lf 8117540284307098763344) (lf 8117414155484147122316)) (node (lf 9224227824150620029098) (lf 105557948629044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 122606553235492) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7969732107153134878732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 846758101054357524) (lf 10000375941)) (node (lf 3825541129) (lf 783720896249823272) (lf 3825541129) (lf 3825541129)) (node (lf 8486466157489704943750) (lf 16107044936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 891816086688284732) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 95668450738216) (lf 945846088949710884) (lf 13892706439)) (node (lf 7583686701) (lf 131948912115752) (lf 7583686701) (lf 7583686701)) (node (lf 131956429430990) (lf 936823495659749384) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389615675) (lf 990910671653404760) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139145) (lf 94561490010128) (lf 7674692312553558081592) (lf 14564139145)) (node (lf 93696104730989123407855638) (lf 819750793317351470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 891794096455729172) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 7969795155348894924808) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826971) (lf 16643981328) (lf 1826971) (lf 1826971)) (node (lf 68723839311917) (lf 15033172020) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564517) (lf 945860936248999974) (lf 7852564517) (lf 7852564517)) (node (lf 3244337) (lf 7969795157547918180364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3309933) (lf 6567788577942053109796) (lf 13355901063)) (node (lf 6862972516324592599178) (lf 864786790262095912) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328519692063694858) (lf 8855401038958056620110) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13724936103172250681444) (lf 1099000917242314812) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10403094675) (lf 100059182432291) (lf 846767996659007526) (lf 10403094675)) (node (lf 7583834129) (lf 1135030259721961512) (lf 7583834129) (lf 7583834129)) (node (lf 1761367) (lf 738667311078342668) (lf 1761367) (lf 1761367)) (node (lf 68727329366109) (lf 6789032397843495747592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 963865983540641808) (lf 9003002001051137835064) (lf 14698111123)) (node (lf 31339772813353) (lf 9297996778346138517550) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 1098983322371915796) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 8117414143935113560072) (lf 3219847) (lf 3219847))) (node (node (lf 1581217) (lf 864776894657396764) (lf 1581217) (lf 1581217)) (node (lf 139101174472861) (lf 123157516910646) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081639) (lf 1004403883382341674) (lf 16712081639) (lf 16712081639)) (node (lf 3350935) (lf 7969930265536739541004) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9518673074317735018500) (lf 3195211) (lf 6936723450620822208532) (lf 9518673074317735018500)) (node (lf 125355869642914) (lf 963856087936040988) (lf 125355869642914) (lf 125355869642914)) (node (lf 141300197728441) (lf 1008911876090298432) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930605) (lf 1004417078058942514) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3416479) (lf 9002812838871671652388) (lf 11476787339)) (node (lf 33538124849165) (lf 864791188308672552) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967751) (lf 8265123247394833252438) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880279) (lf 1004421477716131914) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691175955) (lf 1135030264486920288) (lf 936842188229836842) (lf 3691175955)) (node (lf 1089971177395601554) (lf 9150404810258172526636) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769417) (lf 945832893937762316) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056879) (lf 6567779555349635563528) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 1080966172666970128) (lf 936857581392625734) (lf 103914654638229)) (node (lf 94905178124558541550600218) (lf 9298239972726016966702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005126304) (lf 1004417077119418404) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409359877) (lf 3473751) (lf 6936804515414115024916) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9150449837458353291292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 56630151028807) (lf 9298140903429819285568) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040943823) (lf 1004413779926663224) (lf 16040943823) (lf 16040943823))) (node (node (lf 95118293049477) (lf 13086818320) (lf 7674737337554715590692) (lf 95118293049477)) (node (lf 96218744414351) (lf 927847081589604392) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 1004392885984198664) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130745) (lf 122609506025552) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416376969) (lf 102258474024976) (lf 7969885250431186681906) (lf 12416376969)) (node (lf 31339638464533) (lf 8265069181109560524844) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733373595) (lf 860278798225293332) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 9002758780282980319240) (lf 2023663) (lf 2023663))) (node (node (lf 221207) (lf 136347495497744) (lf 9003002014245277368400) (lf 221207)) (node (lf 1548349) (lf 1080969471201902644) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 860280998456541222) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 6567788564747913576460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3473761) (lf 9002902902068126203924) (lf 1105927)) (node (lf 58827831894059) (lf 864785690750451752) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535120453641) (lf 1008923970718318664) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 936852082962071612) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 107214597963816) (lf 990882085223497764) (lf 44531361882121)) (node (lf 4362461201) (lf 1080977167783411752) (lf 4362461201) (lf 4362461201)) (node (lf 1522279351986053138) (lf 1004421473286946824) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 16980599027) (lf 1098997069152944216) (lf 16980599027) (lf 16980599027))) (node (node (lf 972878684649324680) (lf 11543085072) (lf 9002857885863061717048) (lf 972878684649324680)) (node (lf 135802102669491) (lf 927837185984856110) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067548) (lf 936830092729516052) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 17249050865) (lf 7305739390291907379208) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564815) (lf 1080981565829988368) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 1008923970718318644) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547813) (lf 1004421475300212774) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 7305739392490930634764) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 747687705345048612) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 981880382318559272) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 9298167932724164952142) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028069) (lf 1004417079401119814) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 117653515960355) (lf 936839989206581286) (lf 14161207443)) (node (lf 1466419) (lf 783720896652492844) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 1004393985764278284) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 7969624018563054534664) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043618171440365453450) (lf 1135002771930857488) (lf 891816087560699964) (lf 8043618171440365453450)) (node (lf 66524279136297) (lf 7896071250339426730030) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1004393987374891044) (lf 1827035) (lf 1827035)) (node (lf 3350935) (lf 7969885227341442498568) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 1116978477548240924) (lf 319523) (lf 319523)) (node (lf 1135012671898730652) (lf 7600923351756606799930) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16108011748) (lf 1004418177033715754) (lf 16108011748) (lf 16108011748)) (node (lf 3506497) (lf 9002983962463372509196) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 6567806583544469602324) (lf 1335429)) (node (lf 30239724216359) (lf 819740898920677404) (lf 30239724216359) (lf 30239724216359)) (node (lf 1153027620231151776) (lf 113262583201856) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788193594314407980) (lf 990889780932476978) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3383707) (lf 7969822192339821985828) (lf 13624500363)) (node (lf 103915460059301) (lf 963870381587218472) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 9150593986731289870426) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 111057922941002) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237139) (lf 85765396856848) (lf 1098971775352274986) (lf 1237139)) (node (lf 31339638579237) (lf 864785691287486508) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930391) (lf 1004421473555382284) (lf 136904298930391) (lf 136904298930391)) (node (lf 974943) (lf 7674584199774221926408) (lf 974943) (lf 974943))) (node (node (lf 103914386137229) (lf 12885426192) (lf 9002983994349209714758) (lf 103914386137229)) (node (lf 103916399583387) (lf 963870381587218484) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 972882533879054372) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 666609717912698892) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 7748461254658811691028) (lf 2483134469)) (node (lf 31338833174565) (lf 117658213859356) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736546106405347334) (lf 13825065032) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040714415) (lf 1004421476508172344) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907278172292) (lf 123158389325840) (lf 7674755351953225105444) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 1008911876090232872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12396716473473078771784) (lf 1004400582565707784) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712114361) (lf 972892974609006674) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416458901) (lf 327696) (lf 7969930286427460468786) (lf 12416458901)) (node (lf 64325524299813) (lf 136350985551916) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675210) (lf 1004396185324437524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 7453250292487068925960) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 1008919572671741968) (lf 1319067) (lf 1319067)) (node (lf 68723839311931) (lf 119852807815220) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 1004403883113906214) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 747674511205515276) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3162467) (lf 9002947938064399990804) (lf 4765048839)) (node (lf 102816082665643) (lf 963864884028997672) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286921) (lf 1135030259721961544) (lf 5973286921) (lf 5973286921)) (node (lf 16577880275) (lf 972880879981101116) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907356971112272592904) (lf 327715) (lf 7674611237864660615206) (lf 82209907356971112272592904)) (node (lf 3020234769) (lf 16107044904) (lf 3020234769) (lf 3020234769)) (node (lf 120410953375891) (lf 74774039224328) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315739) (lf 122610311331932) (lf 16846315739) (lf 16846315739))) (node (node (lf 3959660571) (lf 1135001672419213328) (lf 9002902921859335503928) (lf 3959660571)) (node (lf 135801968418983) (lf 1080959575597154350) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 972882532805312532) (lf 14832853149) (lf 14832853149)) (node (lf 17249018081) (lf 8117396129536604045320) (lf 17249018081) (lf 17249018081))) (node (node (lf 4362346525) (lf 1135030259721961488) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187757) (lf 864791188845625398) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023655) (lf 91266713640998) (lf 2023655) (lf 2023655)) (node (lf 3211577) (lf 9002839847275296391180) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9740205152083120300036) (lf 3252619) (lf 7453250307880231714852) (lf 9740205152083120300036)) (node (lf 3020251149) (lf 1135002771930857512) (lf 3020251149) (lf 3020251149)) (node (lf 14832722061) (lf 136353804124246) (lf 14832722061) (lf 14832722061)) (node (lf 136355885498596) (lf 1004421477447696454) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220629) (lf 117660831105096) (lf 1098969576329019430) (lf 1220629)) (node (lf 63225878454323) (lf 8855220876281263800364) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415303) (lf 1004400582834143244) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 6124985639985762959368) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129237020685) (lf 113254932578320) (lf 936852083834486844) (lf 51129237020685)) (node (lf 66524816023593) (lf 9298023799943902789678) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555800657) (lf 1004400584444756004) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260681) (lf 7969903241739952013320) (lf 3260681) (lf 3260681))) (node (node (lf 1368227) (lf 94568469331996) (lf 1368227) (lf 1368227)) (node (lf 516155) (lf 12482838586) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 93465736896554) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 6272631656766815633428) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 9002776801278559600660) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 9150422815860589019164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 1098983324385181746) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 7305757420083579682852) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 864793387331960872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092016033906830) (lf 118760074371160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515480) (lf 945870277333106768) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12282159251) (lf 10469212176) (lf 7969822200036403380274) (lf 12282159251)) (node (lf 33538661834773) (lf 9150449846254446313516) (lf 33538661834773) (lf 33538661834773)) (node (lf 136354476007638) (lf 76973062479884) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105591) (lf 9002749773083725561864) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 1080969471201902608) (lf 7969930299621600002122) (lf 6936696433977169445004)) (node (lf 138001260109995) (lf 12482723892) (lf 138001260109995) (lf 138001260109995)) (node (lf 876579) (lf 990882084351082532) (lf 876579) (lf 876579)) (node (lf 3490077) (lf 6789140486433576091660) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3178845) (lf 9002839851673342902292) (lf 303109)) (node (lf 31338833174537) (lf 136349911810076) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575865442498) (lf 1135020364117164104) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13577380161132323242064) (lf 101162318291000) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 7969930278730879074340) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 113254932742184) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206735) (lf 1004406080123928584) (lf 15101206735) (lf 15101206735)) (node (lf 16711884985) (lf 1098993770618060882) (lf 16711884985) (lf 16711884985))) (node (node (lf 14564139157) (lf 131948911853584) (lf 990889781804892210) (lf 14564139157)) (node (lf 93091568025198314593337364) (lf 8265123224305089069100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956382669815962) (lf 860288693830090772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 6789203534629336137736) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826977) (lf 14362001424) (lf 1826977) (lf 1826977)) (node (lf 35738221977645) (lf 1008919572671742004) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852630117) (lf 909818390569893926) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 765688909715030028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 990873289130475540) (lf 13355786375)) (node (lf 129205167038635) (lf 1135001672419213352) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486246157188972619) (lf 131955220676686) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16309182643) (lf 103361341546556) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570224147) (lf 131954482479144) (lf 7305739406784581795878) (lf 5570224147)) (node (lf 7583670289) (lf 1117010363385823272) (lf 7583670289) (lf 7583670289)) (node (lf 981902380672499858) (lf 860268902083624972) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846119099) (lf 134155384815724) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 864786790262095888) (lf 9002947957855609290808) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 8264961095818015064110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1004423673115541524) (lf 16980353181) (lf 16980353181)) (node (lf 17248821441) (lf 7453331357280361742344) (lf 17248821441) (lf 17248821441))) (node (node (lf 6510092321) (lf 783712100156768284) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021037) (lf 1008906378532159542) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911015) (lf 1099000915765919782) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 7674737324360576057356) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1812045835) (lf 3449251) (lf 9002776810074652622884) (lf 1812045835)) (node (lf 59927477723179) (lf 4832264232) (lf 59927477723179) (lf 59927477723179)) (node (lf 14765605004) (lf 136354072559706) (lf 14765605004) (lf 14765605004)) (node (lf 8121147479) (lf 122608834936902) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243008891726479364) (lf 14631067738) (lf 7674674290458467172394) (lf 1243008891726479364)) (node (lf 92487031319405306755432466) (lf 94562832252972) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 1004406080392364044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 6936642379230459625480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663781805736280076) (lf 131948911951888) (lf 9002983988851651575868) (lf 85837127663781805736280076)) (node (lf 16711622839) (lf 1135002771931070510) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471083827036192) (lf 1004406082002976804) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195149) (lf 936823496532164616) (lf 3195149) (lf 3195149))) (node (node (lf 29140078370853) (lf 7084333436405832597532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564859) (lf 123157785346106) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 1004403883919212594) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 7305649324896429572116) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p34954 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0c11742b58e720ad40e9530580d217942235303818a030401453018b62008411752ff88021a3408d835ca5fb15943a5857aa5f70b5c16c899e89c3107c27052f983b221540be87a18fe61e822bfc5650afd4bde2b8856d0a3d4bd62ed85f0a5e718a431385baa5e3100408d8358a5df1a7c976c84d10fb21fc43e52eb8bb617b2974c71f0e4e1c0a973c03d02064a6421344e18cbe1382972c15f0152067a971c74f0e09138607a84e0a5c31d3c92a92d10b754b7e20e860b0b750ea61ff83a890bb06dc0e081488f8717fc04085a104a621743f387c2a5bb06fc0e68148a5b703ac27152d9a5a24b5296bc7210e0d4b5602e8230a5a715bc2b884dca5a3178c2ef8738874f095c1d342fd83e60bf2967c1e102914b3620f80eb09c14b2e36a83a8a4ab1d3c92a52c9883e13823bcc8470ef14b1e08d835ea58b106c2ec8442a58707dc2ed822c87570ffc1d552c187fe1b541d552bf82c2069295ec60b012e09b295dc73d0cca1bba15ec40305794ae61fe81e30821084e0fa85cf04254ade15c92b58c6a18c42dd451389d2144a12ac1f1010209523dfc2810f7d10663af8418a56711c42458480a563478c3be52af81a2035477352ad823a1402955c03925494aa60db81c102954a9e0f8808504a94a760fa829d25394a962e084288f7f17042ff81f1010200e43df47fd908e1ff2951c1b703820542950c0dd00760cec9059207a40e040a94fc8470f290836024820ca53b0124109529b8e0219d294cc7ff0f2f1f9c3cb51cf8bca473a94bc7530e0d4a563af81eb082d4a4e1f38753082d4a463a0840ca51f1704212524b8b7e00c492551e18b7e4782946c7cb0f194a2e367874d0e714a2620d85730ae2111a2c8c75f0b214a1e35786bd0e714a1604282528f97221c3e5528383ea012c1085281859a0b8c4af45918ada07ac2c841538b8217148d8414f829e06e40a9527f81ea13921a3c3f9068d49f6019842524f701c493cc7730fed49de2e691d8a4eb00cc21252738696473a183c02923a60c1c1ae52718b9a49be14c926d8092476226bc4d718b549ae014815d03a51f1644b87c4a4d3212c933c88f0f39499608e81508d9f1b4436785ba845f07dc11751cf83ee473a931c3fd0eb20df420c526187fa106292fc5cb0d6e17b22acc6d30ab21c1a92ec1590a49126e2b980c90935496e3f7885190a6214292cc04701ca00a20adc6cd02b60e3292bc3ff0dba49563138738a4a715bc1ff86df0e71494632f80f5061d06a632785bb0d1219da0d3c1a7036e06a291ac5a1246a1862927c32701b60412926c5d300ae10e290fc20700e61eb63d6877391121dca90bc62d0c891db62de85cd212e07b401f876d243e485c105521f8b9a487a925c1ed24930cdc148820a8edb1ecc3b687fd0b9a425c01f85bd0851485e2e685cb22c6485c7e9909722ca0cec19b83252072452488f80e9248f011c0cb810ca48b014c03a52438daa1ce2920c74f0e0548fe30b923d90c61eba91dc6e70c3148e640087f4a46f16a42d18442a46b217c4438856a46707b401b8293041548c62fe8614a45f17fc1408614a45b1ba430b479383c205323b4c7fb0ed21e4c07f522b816e06040c681d2a453109430c92278ff2218e43b8862a44b064c05b522385564402910c3370dd219aa90fd097050e458a90dc76910e219aa90bd097052600dc8b281ed0b7a16ac2d3921b242e482c105911f20720cdc074831122920e141c89101010217fc3dfc2550ec71efc3b1921d8fea10a290dc5bd24331ecc3b687fd0851485e0f985bd0b9a172c84b916505260c9410552158d2e049c1ae521181124842406c80d110e1fd2909c0cd1ea948460438129826a04a40e9520f8b8a00f4214520d8cba1b7c188520b8b8e0cec10552098d2e049c28052078f6248164358792a4072034443877ca4031aa43588738a3ff13048fec62b0c8947ee0dd81b9057a1cbc1af51f98c5a0af28fbc6a50fa6225c43c51f58da614ea8f9c5cd041d3b8e7718287050a3bc2771cee3051a3c728f8c08b016d47be2b68590a3db1ab435d87388c37176c1a880650461185e30d85950c2d47ae09581d2a3d317f430c40e581ce03940e951e784f2001a24dc63709350aee20182ba8e1715cc31b849e8e131c2438e870aa38707ec8e147bb8ae6126a3b7c76f0f75476e8ed87bea3cb221c40648018ec6200283bc5ff0bfa41da8f1c8870f7d001e00380030bfe094a8f0c6e90c3120a608e81d290071da441447678ece200a8efc61923bb20348edc88710bd0ade20182b68f6f221c3db51d983ea084a8ebc0eb02191e26427886f0f11475609081250051474e091811f0051474608c81170051105e1fe8416a39f01a411851cd8ade1304234849a97b70f640f184168cf703a418746758cf6169c33a4a9d97b60dcc1b2837115392f6e8e68bdb06ce2aea8e6c36906ea2a3a8e5c287050a09cc7df51c9a1960a347d351c7a1a60a347d551c5938e270c28589bea38703a432a830ea383078408d8150840f07b410351bf83ee16bc1828232a37b47048df91bd215a0c5c89651c1a3820cb418a8329211d46f618d8331210523968de88e5059e22e28dfd1bf2383470419083372101470684e831d224546fe8489119064a453a8dec2d105ce229a8ddc06100ca074a8dcc047021900d6017803500763b8a8dbc1df0819) (ReplayFast.packedGroup 6 0x1c7c3938706a7331e1c43453978cb21ce29cac1e327271d7420b42138096084a9c8c04b23b14e3e39082bca71b1fbc428857ea7171824137538984ae4d7c0e192c0a70f07549c28623877a188a9c2c5490e7e15f29c1c75326154e06985937f84ae1c7439083ab03864d7a9bec6c7071d4dee3ad858e905315c441452d98eb64b629bcc80b109d4dde085810900514dd63a791fe905b20b427953738a3249929b8c2b7057a18c4136536f8b9200fc210820926db1ed43ff536b839205229b4c4c5242d4d9e0f4858ca6cb096c3065267a3a60d7a92ac0bf090d1bc636f853e8d0714242168685022613ca311c6c702ae0fdc2a4873f03b21594424884b0fb6499c438838f071a05f40bf86f10dde495404085ff0c96036c30a885f23c61f2c3d2825305fa1a0c31187a8a6c7046c1ae53618db2059418483aca6bf095c15d535d88e211f29adc2931f794d661818358a6af09bc1515355837607240a5535380ba08ba97dd2fb0af94d462ed822ea69f07a42c7534d8ab6163a96cc1e525b14d2e0ac85470d8a14929a4c293246648f430c5347828e49829a2c38f04960aea9a1c04504214d06934817ea67f053c08d8382a67b496c2be533b8236485428f814ca673172c2f85337885a116299ac05b00f14cce31682baa66318dc15d532f808a4ada996c5db25a94cae2ec85f0a6530a74106531790061fea988c1c902a14c1e2bd92fb8de24b86438884a88330ff420c52d98aba163a963c04b256f1734108405b80b2016c0e952b38b8a4c422d0c86b0b414a8639f85490af54a4631682b88fc31f8442a528581ea197c18847bd90a21ef2940c011003a043292ec62d05360ae292ac6ef0b7e1bc2927c1f725c10ad620182b4a457011c91547c383e21f0a91dc41d25650c1e2008306a44b1004963522188064ada905c1f725b147ee0fb9306a36f00bc081489f8b8e488244ec5bf2475226e1ff931691330b5497d48978da249521d3c403074d2256172928087eb0fd4948488f83da4a82446c601250922263ae8644910f159c92e487f837a47ea43bc03b241521be020922490a700f49274847808201e217dc1f305f5080e0f6820284a307c4128425383e2094a2bec5650af90d261fc8348844b07bc112422183de0882111c1ef0445087e0f7821e87170fdc1c542ad87f60ab2104c1ed041108160f68204841707b4105430183e60c0217fc1f305fd20761fa91b6881b0fd420647f3807a108a292c5670a491e8e3f987a28fe31fcc3f847e18fe61f820dac85303691e7e429879e8fcf214c40e478b90a61e2a3e4c7e70f911ed63f387b48f0f1f9c3c3477b8fce1dea007c847001d1e16423878490db21bc436481b90de206a405c86f10151f3e43f87ce905b21fc4164871911e223241cc88f10711f7644787dc8f53225c3d4476b912e1daa415c8971055205e44b88168fb7225c3ed47d3912e1f4a435c86b10e1210e4358842906f21ac41b47e590d61f923ecc86b0fb1210643b8840904321dc410481190ee20423f1c8770fc51f1e43b87c68f0321dc3c041159112045241ac8891069207e444881e8faf22243eb47a5910e1e923b0c8870ec1208e44388228e37227c38d485b91321c6a42cc89d0e35215e44d871a8f53225438d45a190b616823d3c8590b411e9642b85a0836b1e9c0da47a38f5206d23ccc7a503691dae3d181b4822b1e6408a400f8ed6003a3b2c765001d1d863b0800e8f3b07642b2857d1096223c3ce815702fa223436386ef1092225c3ed8327071949260f685bf24910e261fb8388871b0fdc1c6438f87ee0e3a278c56909e113ce2b484f2890f15ac243457b8aca15ea2bcc5650af14bf60ef92fca3eb15bc8fa441983d6106296bc72925ad4b560fb92d4a55b15c495652df83f24b7a965c3ff25954b6e20f92daa4e71794939420d83ea0832953c601254d49fe32f927ea467170c919523780be48da906c1fb2419056e1fb815aa3e707d48f951f9880647e215cc40305710afe20182be842307d4108420f83ea083a24fc573093d099e0fc826684d707e4135426983f209a229bc56f0a6d11c620e84708cf707ec33d44998ae6126224bc573092d12762b9849c86b710041ad435f88020d7a1b0c40106c1137620f84dc875b0ffc1d643a587fe0e92118c1f7046108b60fb822c846707dc119426d83f209b2185c1fb06150c3e0fd830e89cb107c27244df883e137a115c1f70455111620d84448a0b15c428245038ae2140a280c5710a010d66200835886bb10041ae4bdb87fe2f6a189c1fb06250c360fd830c862307ec188426f83f209ba223c41b088d110e20d8442887f106c21f444188361102271c41f09c513f62b884fc89ff15c427f441387fa104a20ac3fd082910461fe84108b1b15b42c651cd8c56473229fc56f0a7d14ee2b7853a8a7315bc29c453d8ade14f22c5c56d0b15163e2b6858ea60b106c98252ff86fe4bfa969c41f25a54af60fc92bca64f173c941529383c64a4a904c571241149460fd9250a42b100490a461b83ee186a992c5cb0ce54c8e06d82fd251a0412990c061045d4c7e01e84268f2b211c3ca8102a63b172c98dc5ed0b5e19ca418c85310611f5643f87d4a6334c3c334531784ae0e9298ac161033d4c4e0ba8ef0a62319a4213930f8ffa21ca986c0db25cd4c2e0f38416a6134a7c439530780c2)) (q (ReplayFast.packedGroup 6 0x8d4104549d85560ba2a4dc3ff080651baa4cc293040d525e2ff889ca92b0814a49d23d0c29524612182069a0b0b1416d8b7299e333c4a348d04a91f219c3c2946aa91b3ad4a45c0dd02051f3620087cd08064b0aa40c4c70bfa5202a44c1cb037a0542a2fc6ed28bd521e01f80331955521635a85ea9d7f03741ff840128aa0c4c32a8ebea90700cc213927900e5520631d8614a8ff1de492247998faa1e62a3eca47059e293aa3dc0e30ec151e60748312a8ef0b9c1698b6ca8eb149c26e54738b6a19caa32d465084d51c632992cca8df022c137546d833a0a82a35c081014151a61ff840328cf182c04b826ea8cb1ffc3bd8074a8c7180423148079006201aa30c7ad040d08ce2f280690465517e2e1820b247a47a2a2cc08328b1517627a945b80be1112a2cc7b30f0a0292a2bc6530ce151561ff840101ea197c1894db187fe100c6d854538c96036c3ca836f2613040c9848668a8a306743814baf975e0b3c5ab544f839606f40a454498caa0c325d2c3b51749510604080a4a87b033405054398dc619e2a1bc3870bfe09526edc6b502a13756050800900dd371e0e581bd029536d60cc91b8940f282450383b7142936c604582669adb194c697c5cb0ced33ae27a888f8bb21112439c64d01c6133a3e6c3ff08021f346b68ceb1b620c3492893d1286e19546e38d2f10e6376c138888e9b5f51441054ceb8f9a35b420083fd288236d2439c401080621cc5a383ff17221f346b68af9049a36bc133808b1baa0a4c6754db5880221cc1fe8b9314f2100c6da47cd90e6100420183fd287251146d888731bb64b1c697944f007a50f4325879585fa1e543e6544587fe1004186830b0b4e510e00a8210a87b50dc1938db0a87350f45c98a791b6b0b245a34cb18a0e052a439d445289235b46da88730b8e50e2439cdb5196204ec697944f289235b401d94450d36510c081929f10e6514c6d894551bb6192c33454559b6a1adca22545387fe100418686470caa19a46ed544f87fe100406c80db061636c2658d4491ada32c4121840107fe06f4a278db50396052c9e88db1288a32c435b8ddb0c9651246b685c700621a6ca21820928a31ec44358668a89f36d435f9444a8972a0c1b58ba89b6b36d4a248d6d0482512aa26c65325b5512ea218a82a89351149639449039606f435f85cd2686052aa24d2c7039606f4a23c5cd042201140a45445a88610041fe8bcb070636d41b6836f14f9510ea1b8db1288635b4a1e8ddb064e4b1c6975443a86e36c420083fd28830c5c1928db51bb650fe35b8382a87b50dc6d881cb037a10041fe93270b9e34bc1088319008a36d41c186b9029550ee02285cf042150de1ff8401286d50e635b8ddaa86f0c3418593d10b4e195400a8d2f0422376c19d8d6ca86b1004201943380ba08aaa11c4c3284550c61e183f4a7ab0fdc36387a898a706ec0e193d497db2fb45d383b717392fb61dd83c317d930ee1db81130d0a0bc41b2834707ea1f4c3f449a59876269461c84ad1355269625a84a9134930ee4d68c3b0956314aa17c03f08424db410344d98b5e110c26c542d83f207dc15c44d989b214129cbc65d272d50ae81a915f067642529ddc02926064eeaa14c03b0405509e0f4811d0b1a1c7c28154258cfe143434f54238eb647baa10c1c10a7d20be08e814a90370244043847c8e1f02f4417882b10362124243870f281110460f38410a83f00c412285c7066201d43d68208a83b0144019941b80ea506693c8422a82f05b436f853aa5c31cfc970541583d24d363a8934ca5830f7c96053c383d64f0aa09c69506c1504639f85430af9503e0f2858ca81b1d2ca04540b87c6105aa04c1dd096215fa1a4c68502260d22a03c54902fd50163ea87dea80742ac1218f68a803152456d53ff8b92109a9fed3f30051496604581f924b14fee2a38c86a68307640ac8545268215ea9fcc28d050e3e7a5a0cfd5050a426a4fcc9f9168215144fd49f98a8615244fc51c9a3920a1c1428feca7ef049c28252fb8d8a4bea9fac67f0d454fce07980ef03a54fc61ff816103a54fbe0b083aaa7db1d748ff53eb8e3a19129e3c63701921272636c5c5084a4c3c3334c3d82264f1a4ead3d123791f763ee87ea937726ec4ea8c6d094e31524ddcc3d1376128c4d74c3d896212ac61e53e982c24b2a4c4c365131117d632a86768be717cc2d185f4a7cf031411382bca7cb010405b53dba7b6059c18553e380a208929e4c63727914f860e48360a7b749449ed830ca7bf169c94e53dd8c1209b29edc65d0a75213e40d884ea7b302d41ee92bea7af0d643488310a7ab02d40cf53d385e2056a9e8c0e906154f3e0938502a79b047428152e18af64b8437752fb8e7e4bea9e5d30305794f2606482bca78f1a141a352bd89364af499853c18636056a416c469278120664168818a78b059c0e953c38ebe163a9e0c71d0e4214f40e187baa77f011c8f853bd808e02da3cec5490f394eee12c82baa77307241af53b78bca01a4222538187ae4e02998c0c926614ed601c8425276702843e0c7870ffd003e00787c0a6f707949bd53b18086016c01453af823605329d6c5a50b6a19da9d0c25d27414eae41c884aa7531d6c90b53a78e9e485a9d2c75d26154e8e394935ea7430c0c014539f8b9a17c29bec15726f94e760ae815f00514df61de937ca737) (q (ReplayFast.packedGroup 6 0x54ae2429518aa5310a43e080a4aa03066c2b6856f2a01549e09f8d7aaa4b35bc9828d84aa4715c42b98ddf260a3a0aa77c5710ade53baa90c0370415547e32a951d81d20c42a5cc5c92971546ea2087c1254953c6a788072aa33015c2e98436a513137c969801d0b5e4a22a8bd2ed0d49545640692a4aa2717f4413880310221fec23280032549544614e94faaa1f1b9c640550d8bfa148c22f550b8d724bdaa84c5710ae6538a90dd21b0ff5541e0e685710e6215cc982843f06be16bc18754978502525a272c5b509c92d765ae87fe948315b42b78a41190215146434213854a084aa82c56f0ae6540e04b860b08e154063808560a9ff195418854fd803602daa7dc5cf24d953e62b8856f24fd529e01f94a6a83b08e4a0e54f78ae215bc2a18c70a9eb15c463c54f38a2220d641a87f6a9e31e043ba42238556088aa77c0eb09c953ae2b8856f29d553b632992d2a9d703ac26f54e99a2233dc93fc41f24fd539e19d8208a9cb340c9828ceea9c7017c22054e1948228e62a18a38a9bf17f4a57c5c1295d4b6626292d8a9bb079c1c09260a4871d3c921528d81b6192c1938103251a0bfaa6dc057044553662f785f10c564a1aa6bc6bf0be153562ed94c0a9a70a4c43b54d1a9a20c941938ef4a9a33bec19d8f0ea99f48143c154cd866e0a3c10554cb87d20a9aa64c0cd298f020c05040e181c201fc3b054c5828a04cc0e954c3810617f423142558bfe0a0412a54c1869608c2a5fc6d50e0952f61a5830ea977112c21253f78d2e4fdaa5cc03f0415477e04185fd23be118aa5bc0e3063a0bfc1d9820aa96b10041fe943ea9674c5c21454ab846a081aa32c3ff07fa066ca32549f8ca6521e29392daa8731ecc90cc7fd19bf00fc2e4842887671f2c3d5424f87660864686824f19be343467a83230b9200fc3e69219293d386e35c929a9a6b172c32986b50ced093e6b3824f1a6a359c6f083231c36100c1fe8b5197522d441618b009c37359c6f083230b9200fca1c4d67853636c2127cd670f9a093c69c8e1f067652aa6b3c24f1ace172401f94869acf0c941918d66849f093c6b08e1b0b9200fc1919487a43209cc105424f8b9200fc13e824f1a724864a43545d81c65172a43c5c9007e10041fe820b062e50fc69f424f84fa172401f94870646082c12787aaa90f172401f840107fa10a43ff87b504160cbca1f8dfca8cb1c041f7545d8c9a13421d9c2191a1a0ecc7008d43007e1724191945d0f661ff49528e5c85f30aac446424f8f9a07bc1ff840108062e545cf8b5105f2093a1d9c2191a1a06f40e283b319ea067c18e9465054e0ffc1fe8afb15fa0ed44f95465852234721d9c2191a1a0ecaa2ed49f0f9950e61388559a432082a1d9c3ff076634e418e8b9f070e15621d9c3ff07fa0cd45cf8ba907660ed458080b5141936462ff86189ae30edc57e4d298d7219da5b1c6b90ce915662e4803f1a6a36c4a4d82711ac217dc2d285b504161ebc43191e10c3250e46b342218fe2221210ccd0d1aea3394a2e82191a5235f418f87cd07fe100c1108d71070e1562110cd7d063e036ca3242199a1a51746be8d7508020ff410c822105e20ec45ec422187fe100c1fe8b6317e20b3c4c6421987fe51746be8d0d1aea33941108d79043235c41c387cd080615661558b488433011c6be8db1293609c46d185f70b4a16d42e08559043236a435b86768ab31c94325864d1b52364407592db0cf2156408642198f9a07bc39687250802100c33186e90e0a2d6491a8219173551966d882712936368c2fb85c1296551766868ce507fe0ff4a2e83eb032e52d4694545d844235e4a328d29007a3394a2e94b6a8cb368c2e0813f1b2e1f3409d8cab290e014422b823d28c952d6a5a886707fe0ff4a5b8db107da35c43718da30b8217fc13c8618a96f219c1ff83fd04e20a6c6d18d710b8217fc05a83ef0dc61862a5ac03d28bb1ff49528da2a8a30c9c731c5c5007a398c3ff84289cc7036c5aec79702051e5606d803d0f2908866ba822119ca34a473187cd06860ffc200840307fa0c546be819707d60a6c6b882ab16b9398e3e6834308022e52110c2211ae91dbe3b787fe8faf1764a2e42218f9a0d0c11d8319007a036c20081030f1a1e3c3db87cb0fae0bf41bc859b04420b3c4c24d0d9a1a398ca22945119c952ce01e83ff07fa10a43ff87f90f2e218c0828619079252b61de8bf0a8a30ffc200840307fa0c2c9e8830d004634a42da865504de36a46b894ad28a20fbc1f6819d296636743738da2a8a336a4694872d07fe1c941fe86e3296651441f554b384e2368c2ff94a9a952219c30c54ad87fe16d4201826f1ae236a469487cd1afa0ce4a55c2ab08062d4276dc40307fa0cac76d54a3853236c2903c7b704453b6e2038b4a9cc717141ff84010b82512476d4d0d8b92528473194ab2942398c66f94551a1a00fca5892069cc752b401f87cd1cc60cec90787ff0f6a527a731c03f0f9a10a43ff87970f6a528c11a8e629d7f17fc30a4e639d7e0ffc1fe8209040e0cd41388e6307d605c407f54b1846a1f32a57c429244e1852a56c3ff08020c342da949b1a6a00fc3e6823504e6529a75fc0d91d7d52aea518d22a9531ff490754a7a432081a903c33b240e0822a52c4552905528e1ff84012891481e06e9206a9430ffc20093d0849f086412787a4a93f) (ReplayFast.packedGroup 6 0x3c4afd562f83ae0f241fa562da32a3e142258f70a32b113422b9194a9a307f4a688f0906463d2a905c7130d411c6e2b2871b24154bb6332938525da1a82b15d5b72c534d142f9562786761562addc2f121f12bde43c86a094b7294416f8932948f56f45238a5b12a60b2c57b55b7913256dcadd479d8e7e1e72b12c443018a0adaad4d60d00d256a2b11c98306d225cab10c541090134161a1864b0f2912a649f893505bb12a449e42c79a0a0b7416f82c712bd3ea603282309e17091c11d8f0a9f373e6c7d4561f864e3fda85ad0b51ffe0c9c842561d828e4722608cc1105ba0b7c4c955f1811257c2b0dc4790b195866a6e83d923e157fe14690b2ab7b57fc16f82c705b224a244cd5bd11320b7416f8930ac2f430c1468fa4ac2b1a043a295c4ac2715543815611ac22114c22b8f16ac233c6422a90beac1f05b41d6560d80d208bab05cf19047a41b283dd0cb04f241eab04c6bf0be5581e02894829f5341f413b8fa8aba30304ae84f0d84f23c327cdc28d04f23e6ab02d4d11e3d580e861827920f15806b00840c905720ac78b560184421a92aedc1c32bb60adaaffd5ff127e0b044b555ff858a0b5c53955fd80ce13e422255fb87260c424d6cac705ae26b2608c9ad05b63042682cd05133e0b0c4b555bdab7a226449f55cf8e521c84ae755f98e7a199435155f78c36074aa7ec01129f956ee58e95bb14b5575e862831b210d2c3eaeb8b0f06ca2c7aaf0d5e11e2157d61c894dcabe708f483855f1830e02da523ca47059a0b944a255efa44e4a92af6c3810be5291e49382d3148d42be22590aea66f4cdc22b844b1e2957ae0a3812f0a054e360ef938cabd32944172894aabcf14649e655e59e3e113485a53379e321134858482b889a42ba404c42d266e13cc4158808abc701a496255e1889a424a9bcd3790afd577e3fa95dd900210e2a52c0d52949202e4058880abb70e5c0499370abb30e5c13655d786d20dcc58555d583be5712ae9c1d92b89574604582b6ab9f156c38155cd83be143c9c6525ba5fa496c40e538d8e964e3440e55cb80a6520aae4c023016d571eae382d305a22522ae3caf305ce2512ae2c50f2a2f545c2bf55c38f0a531a053c6810d49028e0538003014557062c084c6ab7f017c96255bd85b60b5c55c55bb85c2254aadcc479215156deadb894905c6249aadbc2e505ce293aadad27924e956ce1678af6962b19941b9914e96232c441e183b116292c4658883bb164156c6076830eab5f550c03955ad819a249a03bc0330ffe1dec03b55ab80be110aad4c6372b05569e24795829f433e8414582891f513e867d0828d2155569655e83d113cd49de0259276ab47036cab5554d86965534a60555d90f21a8aa98c5a70b460d2ca60801d062552562e19494a96f1934a5b54538666514a9ddd42d27754fae39493ea8f870a043e1523b8c0648ea183c5b7060d48a62e09228a97716fca985435807252ea97dc54325f51c3e253870ea80f1724a17520b83b2501a3cec3bb0f392316a1a920a914b23144525499806e5262a69c03b2ab9490e1ff924283db07b4a6954f7807210a2a7ad4f729e956862e091e8a86f09fca1b53fb8a8a4feaa9ec5c92a79565e1409596ab3f1d7493054278a32509a9c2c1d927094dce0f49372911b07c4446487783da21da40ec74b103956760229276aaeb12fcaba48c585960b1446248a591420b04452559b87da0fcc0b083acab33005c00c92f28ab317242ac5597810217fc12955958b8a564e22b8426ab23012c0cd810cab1f039408653cf8d2e4f3aac6c5cb0d6a4bd2ac5c5d50bae1ce2a05c1e3281556263408346936f022c04382ba909f15f44278486934b26dc4d25587865e0ccc78f4f6f8e5e1ca433092f298d711542248f6e937307040dc81a089b3007409084d8936f26e44db84a7096631aa4dbc9b9136e12944e955858c0611c24dcc4b1095e128c4dc55838bba110aac0c7370e5e15c409285032aff018c0e94c1b9836129c607557daafa03540688eeeaafb3dec0668fe6aaf755ec814831d200555ee19a831f2111409e8138323067644e2813d057064a409a812d025064a0c8c8275025a04a0cec89951bba5a246ec1185579a72e0c42abbc62f0b7555d62a884690b1f20b42c781b7037614f4ab9c7290f7555c60f5875f0b19156601f8558a9bb022c13653c58ade4f129a2c75929b910560f1841482ab05540e19344aadf07640be556d9d3a54146fd556b8c960bf2ab4c33b064e35daab3c4e910e555960cb808b05364ef2ab1c37b0299558632a94bcaabf195433954e1a9c228eaaaec32f0411512ea258d77066a380aa25c323063e35fa5cad44b1729556e00580feaab3000421355578b4e0842694c5cf1a5155560179244996307340df8cb0a51315c42b79288aa4b15c42b99524aaa707340df814aaaa303a4086554f832e4ef2aa6c01d061d36ce2b885731b651e3e3b9878eaa9700ec0814db39c0e4c146d9554981ee0532aa3c0f725b955162b885731c564c146db54e58ae215cca7255438f6e1dc217cc1f104ea0be2aa0c08b04d554fea9f83170652380aa9fce25063a37faa9ec03f084954ee2b78573011a11c2a9ccd4d2a0a34daa9bc801249954d618783acaa673a642918ebc8f430344a35471b8f421c6aa98c6e70ccd525ea4b952fa44e4aaaa96c6490cd1)))) (q (q (ReplayFast.packedGroup 6 0x1a8e390872f0a32579c2c685dd0d4515e625380bd0af1409625190249707142c5c1547d86220d829fcc50f0af54dc64b082d714d149ae4b282d714d9495600d80c526e1493e14382851f2d472e02491f0a16b09e483a4b41a7f22d02844c7290e421c123e2c7c513ea3eee9a2964697033ca4121906a96ff17542f74b6789622132227d02729a2113c4a94b61898a47ba5a7c1e90c5218ac390872f0a32579c2c686a3a16a1a8a4fac9f50c5201542f84a939526053a5a1c2431e552cf61b9963e95031cdc39487350e5e4bcc92781f903f62a0259dc35d06b6048c1174af5846a4052540ca8106c12a8e0db84168af71cf42bd49f580aa27d2549c11d0a3d15ee0ec857a950307041d64a0383ee07ec1ad47138c0a55022bdc3cf0a921994389857a93eb17542f546338c6655da4a2c66d0e0523361e789f4909f474493541258a0213f40928442902f107c20d84fc890f142424347c58c5a015431a85ee8f4f0ce4866476b864e4222379c6f31686142459e46f38a1e143459d46cba3aa140a364c6530ced1a8ead5843f088620bc00e9581030a04322bfc6f32c0515e6286848687130dc4a18434583ba213a0d5c16303410156b15862d00aa06aca3e8944858703a4ac842c18196074a156c6650e8a15e2126c1d9123506ae02a962b0c5a0b0a08ac50f2ca50156b15862d15ea06ac02a8115049a0b040f58b54849b07ac543411580aa1c840d5962b0c5a2bd408a82c10c5a07ac5c2411583ce49842d3837b082e0f6c18685a504d204541268a0303d62a9a126c37b03d62a6208ac1eb14e10156b15862d15ea4d14b3085650e42079c20b81ab07b64a4c57a83af24c20decb15862b0c3a1d1435183fb058201545408a7913c229ec05f81d902ae093453f850f094615fc42487c50fb61dac15683450711015657a86a305821d1439081e724c2169c1bd841703560f6c186962b0c5a16941349293075e18ac2de861d169e143c02a8a03154658ac39081e724c20dec57a81ab082e0f6c31685a504d2169c18686a3169e128c30e85bd0c560ebc94987450582143c02a868106c6574c4f2405587f615944f18a8d152623340ec824d02ae02fc251857f10921f143ed88170ed60ab41c7838924aa015436586c905ea10bc21681150f4d2d3e1608a911542280e12682f12b760a1c1469073041a3eea351caf52c5618b4315872103ce49841b1837b03564a4c35182d72c5618b44b246a38e8a29ac53189df0d02076453484a32b8906ae57a962b0c5a4d14b30962b0c5a2bd40d582d7058225920d5caf52c5618b4af48af52c5606ac351894d858a24da351c62d0c5629c45348a6b125229dc33284a7268a131433a85cd2ca106ae57a93452c5618b4b30856515ea1c840f3926106f60d8cb15862b0c5a18743a286a3058206ac5a68b4f168e2d6428784a30d02029cae2887903b24f544fe8bdb169106ae57a86a305821d142ba872103ce49841bd83632c5618ac316894d17b6280c5bf8b8116c22d9c2878681014e0bc4ae2887903561f4cac44a038e4225345ed86a315ea0b0416b81e724c20dec1b1962b0c5a187433287450aca25844ad895d0a1e1a04aae494d95ea1a8c16087450aea1c840f3926106f60d8cb15862b0c5a25345bf8b8116c2472c501494d95ea1a8c16082d70e42079c930837b06c658ac315862d0e8a25844ad8963129a2452351caf52c5618b4af4962b0e42079c930836306f62bd4b2e82c50e8a1594315862d0e42187449995d1126a24b428784a30cca1a04351888310f221449ea93852cbd59763a285650c5618b4390861d14d629a45308a6314ee143c25186810cca1a8c441887910a24f549c2965cacc3598416b82c112d9598653a82c51281597e4888bdb125d59764ef8bdb14c9596e3328adaacb31a04976c7452ba515e6389857895eb58ac316965915e92536251868125d921364a684a312951c4e426884b10fa21c43518713257559664a782cb14a9595e047826aac9f14fc0e085048de70a1c379507bac9e41ea5c0cb8116fe128c5c544878226121a379d10f04e6430a353c73d0de61a9ab2ac6651505594e1e3938caca346c414390c4890f10b43428486ac9f09cc1439112a397076434095c49f3709cc79d487ba3963e6a379c87b0de556ee12695baaabb4f54aae564d872209a2b25c7450afd5926011801d0195591ea3e82c3128b251416a82c112bd25164a482c912890b0ea3e892712520b0c498547da8fa0b5c17082cb15e551f6a3e82db058a299ab02c961058224ca9a6c12706c107ae26281eb269957a6af482d705822562af4c92b058a2982ae8ca77058a250a577c94714920b2c57755c7aba24dc297cd2f90af956ce3a28ae8a04f409c8629001064e421aa68d4d12c09296eaf482d914b520662a8858a890f2064243533d8a920f2492d476580e61dcc3b250b58022110a812c3bf27192c763a5933d103921ee438887a92a7409485a45a18b4219aa0d9c1b3090d0b1e16395c712a656cc58e56458a1e128c9c65643807e10a2a6dd4db1efd59061ce81d2ac7f0f0492d563d8ba610eab1dc2ab111958e60b6816509c558de093835eac6b00fc1045207a40e1eaa3c4c4b10e8a1e22a6dc44d231d202608988088f130774287857f0f12035a8fbc5d329b50d268fb8348ac673d4c2269150ac63441c2268f38abf7) (ReplayFast.packedGroup 6 0x5c2e3498502a7bb0e649ee56fb8c5a47e4b7d82b8ae1316b42d285f0a7874f0c2628590ae0f4e5c186570598962ecc3328c489b5f171c6d757039e8e112c7a153c3a78618b43ae85810c894f0e26293c2abef57dc8fc57018036030411891f88caf196c32b8738adff1a3c39c865b0a095bf644b826cadf7030413656f9aa7a208425b56f7852e47cab7ad2c50bb2018c03491f8ade7176c11844bd897a208641087f8ade319443278738addf1adc94d47dd8b9e19e21c5c7dd071538de3aa92169c6b38dc71a81d2addb1a2434385baa4070dfc9124347a98e480ca6142f385e60d1ab75c74d0e05587e02196c29f3b3e3c1938f9ca0e7587c83956e98c2e4e6405156e78342026412756e58d16140a55cc4db0a7d29ce2d685b509c6007422142d185a229cc49f82cf15715a162d785a70bd551dea3b9684adc7178439c5681ab1617aab39c183054d596eb2d8ad89317262c23f4bfb97da2fea0f2c1e50aba4ddc96c85f2a32f465c7c35157ad02455a5d7cbaf2ce50b46b7182e705a224a2b71ca6705a624c2b70d571027e1062b6fc5ad0b4a17aab6ed3b7057a18dcb1f53778eae14742c6415f82160424201930303a6057c9bb56db897e4f1ab6cd42d00524c0c02e82bcadaf005c00f8078adab0eec1e18bf097f730541d88bfaada7107423f56d182360522b67c4bf09355b362e585eb2d9716bc69756c98ca61372b63c5d90bd53046b638c11162d5b1eb638c1112955b1e1738c1116555b162d780629ae3269c62382e718192c4603c805900be127257dcb1115f635c458456c380be01e23eac3e90e1106be3f687e90faa1f6c0d78346ad830f949c156bf816a069ab55c5e90bce1b3ab1bc11b06c1080e0f4851d020f1d5c8f7406f819a0a14101806e8203041c0028100ac1b2f245d482e712f152162ec85ee983b090ca4c49ed93be27b416889e697df1754a424a25944a2fbc1de8c1c97e7279c55e83bd153d29165228bf2ab5328ac61985471859564e0179592a86b1704a1a44d98d1e1362acac0332b2952662e19498a9b31a5cb1b53e98bca58325f0c3e127d12f5e2b994d895bb5aac5f0836f06ee2f5a2efc5df2b512b0e56e8ac297c32f841b58c12ad5f489c2104861903e21829adcc451892142c620427ba6b65abc7f4827b21855af602f9582944f308c513854518415aee02e969cad7310a4b5bc54b2d6b21043fc56b3812a14cc0b75537aa6e1fd2b58c03d007e4002b57d35b221d5ab62ef822cad572ab4564836d15215aa62ea85cd0bdd43f62fe85ff21f94d6eb54827d26b55aa67d2828120f15a9e5278a5d06da292ab52c1df03b2279aa31c08528c55a8e9b694b88f5b07e40fa82a084071eb410156a181ba4b9ab4fd4b926da54f2b4ec5df045d5a6e01992b2ad33544ca2e56978fea479423256958c9219aab49c50d11f95a0e28f8adf823a1412561cac9158a142c5614add95be14342878adca0df0ac48375617a3a2054203bc07724e943ae029805121d53e8e2268fa2abf3197cb41556f9e6609f4788537dac2e0a1c7f482852c2d2a4e5498148981305642a2956e948b29141db83c91439291660383b514851f869c287e126f9287e52283b70792287a522ca45076a3022247c1e90e421cbc28c848e9faf3d6c0668fd6ab1324644d1438dab1206be0d7838c981712ac6054221844257e2957d2af1fa203347a9569193460f3c4b9568fa50a4fdab46c0570449262ea3382a29233246448d83bd13155a2e1dc83bb14615a261e78c0692330edc1e48918ad0f0cd482b4b8585a62e12a3bd477184a0b3c5c35685932e271416889649453150c51455178e8a19fc2859516ad0703d42715681889a3d6ab3fc82b066246468c8844d1f0159f61f782a0ac47505433a49899312588c4d0498993120dcc1b68970931326245e54c1b8962306ab3dc0630a095756340836d2ba959e6340836d2c0158f602b963cacef19944e455c583ba5712aeac7472ba957163a284b12b8959d6b3a83c30792245ab3ac92507822602b2cc4a32cb159ceb398958975f2ebc17382d3169559ce4bf82d112e5465e2269196abcf07a48f7448fabce123c8f7566f83ae59baa30d46100e926f625189bcace3306c4ce566f87825802b36c2a1082e022c0db965e87a71bb41e9565da352597485f564f8e521cbcb27566b8bfa52529bcd37908b12fce5158bf3077a30cab34d139063a4312892d0a3224a0c948bc56678bba111a846d007064e4232b32c655061d598e192902aac031d1cb00565f8e520a6c1d49652a43f014c018921eab971704ae5565d8b8650ba874c05300a243a28c9cf83089a464a8cad1951f09594e302826e98d731ac7bd844d231559460118310ac7f177421f5119863e448a617d14f205e0c9c88c48179462151461746cb902e1b2a510c3b107820f0c5104c27983e309c2868c0cac0b14246095603854a0ea413755eb9862142461555d3889a520a5cbc67f172d57462e09482962b0f0c58a526b875a0fba59ed23b08fd296e2a48b3c8113022404381d2935b296c4d6494d929a49aaaddc0110026032a9b8c93d094624d2279c0f107260c2a031c06308850b169b882c52c0906ce33f842d036613ca7cdcf9b1e3941be302826aa0cb08f4837827920c914ee26d853aab0304fca684adf95ca142456f5577ab5657aaaaec09303a5)) (q (ReplayFast.packedGroup 6 0x159462784690d261764a2d858a8d2715a42b284a10de1162e22984551999124e2b48565092631ca2c2c1c1039255cc29f4493820e160c25085850b161cbc3948493284214022c5c4a1020e1a4c0e4858a8d2712842c18585020e140439384df0b1711a43dd44df8386125429f41078b06159c2b485650942137c0838c8f18a21a4c2c585010e3e2744259864519291a4e08396f88b17159c2b28569023a323a2c2c4ff09fa0724397849c820f15a42b38c710b0a160c25084df0a0206e48f7875b020e13f403d97372e3d161625085830ad6159c38f872f23de06ec2c287bb18b516162c184df09421c7c8f781b909fe106c349868f00f6159cb8f88ff1925137eb9485830ace128426f97330b15137eb9485830942579cb94973500f6158c25087210e4a1d5c2c2875b2e3e4fcc24e84df2e6f10f42f557358b06159c25081bb23de5cce3ad972dae5a310ab7cc5670aca31442b58c690c565be2649c46b0b75273624b84990e5e072428246f1892e18ac4e684b31925163e0b686f08b07163c2b3856518f6163c2b5856518ba128403d85830b1e5ccc2b29735092e106c480972eae6b18ac2c78565188a320c25989c2ae67163c4e5c5690aca31ca2c7c5190b1e15442b3856918e1163e28c89cb0b0612842c785192e6315ac2b48c58ae5f125c3dd84f5087a070c9ba853eac9f593c24b572d938212cc63e53758dae1b6c2dd45d18c561eea2c1c56b0ad217442c1846918b132462b5856518b917462c185650ad611a428c8c5c8b07160c4e585190ace159464885d118a25be42b28567192e4dd464c866517a54dd62b285670ad64dd463456f9ae4e3252648c5830a36272e2b385690aca128464789cb192231363ad934e9397159c2b489cb1899160e2b385690aca1284b7c972d191e160c626972f1922272e25989caae5f159c2b4856b23fa318ab96c56b0ad215942a8846918c932762e28c9cae571ed4a4c57298ace159463d572789662742b7cd6f92e4d13e627c849503a55c9e2b385652e4b146463d571f8ad6159c62d56f98ad615942a8846918b9521e2eb868f0b754ff63a7864488db15ac2b3846c9d6f210c2a64e578072023440684249b330cdc2ac44678ad6159c042860108cd2186006809e897304f46b144b7896e32b2236c805100220443fa846100061092046c56b0ace5ca203dc5d1011a169c03d85cd09721fd43ff846d23ca1ed44308cd7195a35a401f93c5198a3324293847725b6328c0f68ca690c31fdc40f856b0aca218225cc5bd24ea335c656803f251d11b63fd884308da335c6508cd088db16f406a846c80f7174404685bd00f61fd421044b79a5604f46cc407b904621bc03d91e51ad2169c2de84b7027a10843fd8843106e15a42b2851119423b1c75b94871d1912de03d85cd0ad6159425c8d2b241e1fdc40f84b69943159c2b2972a897301ec31e96f880f716f425c803f193a5c7ca9e96f90fea1ffc8f287b510023aecb92807b1cae358a03dcca10b5616a42b585670ac6010c075802900f611849fe8e96ae4b15ac2b4804f00be10d473e53fd812a02440944e5785be21da64ec427262e21be2b385690c92132a25cc5cd1b4911b62b5856509722084210408d8b9a16f422a845308925c9c64e8ccd1cea3664adf803f278a3adc214805f0b5616a43fa87ff23ca1ed46b492491d1a395c24a808d1ab2010c075846d0051023664f85ab0b52158c0f688771a2a09c4020808d10de4ff264ec5cd0b4e168c64e8cad198200fc9e28cc909ea111400e92c8a78b159c2b49724993b173464e93c51b055c96324972525494f1601f972d1a020a4c2ac833b27895cb62b38565254a1fd43fd91e5108635a473484771cf25cae373854aa78b04f46a34c9d8b9a168cadf945b09ea5cac6c9803f0b46516c27a805f2bfa4a943fa87ff23ca1ed46b48e87092a327468781ed027a354a64ecc9d0b5616a42b3856500820234014851902864f1463d572b8b7a159c2b486490996200c3fd8429241e00fc09e8d2aae4f17342de85a30ace15a473e8da519ae3b2ca2d803f09ea3aec32484292e4b4c5c26544b78c7a12da760c087011a1eea6b4c56b0ace17f422f486181aa12e22e8c8611ad200f4b92856b0aca3b0476885d10b7a10943fb881f096e18f476e4ec1ae4a21846b485690aca53cc3f945d190c235a4b9297271d8200f42b5856508461fd43fb8801103e12dc31d85690ba23a0427a8c408ba315ac2b484330ba217bab94c08308c15c9e01e8423262e5c8ab92c8611ad200f422a84530892336c7688e810bb2516c27a8ec12e46200c3fd84290b7a146c2f857238ace15a406e84ccae4303ac014571d8eb6162a430c8611b565c7466d845501aa5c7e2b585652a7a208425c571dae4621846d585c90ad61594a9e96f90fee207c25c82df05ca50bab7cc56b0aca5be26fcc64d09a52186b90971d1a4a2184ace971f19b521862b5856504e20a646fc8edd0bfe18f42e0861510c212dab90c45508a65c8466d571dae3e336cb8e972388a65c8609e8ed0ae3b034401c971cae3f00cc06a84552e3b15ac2b284b9103e1fdc9478edcae37193417e47d58abe1f52b8cc753082552ae2e494aaae2f00b403956e58a365b9258ec1df16395c56022971380ba01e2b88c66d0cde18cab87c4010d1a1ce2b86c5e90bce16ea02ac0550c89) (q (ReplayFast.packedGroup 6 0x479c6f894671d16366468980392556020c3fa87ff0f2e1ed4b9f8d5703da365c10e83270672384c72a830d052e16d4b26421d8bfa1f3410e8e1328aa523210ec7cb03de192c06d87a50ec20874ab5573f8f6a5cfc9638d96ae7f0ffc2009233064a5d026cccdb11ace528c1388e551b32365a8f3d74323ce5cfc75a57439aae5d2495597432e8a384aba4cd571a1a51447095743864e036ca4bc03d16b9479eba18d97292e479c689549781d6515470994970f7e3b141c395911ca9479eba18d970b9a17043e6974910be219c8f187fd0556479c214573fae86365cba28e130c9617043e680e32e7e5d2c21492ab1a260aac8f391e310be5d22ba5c5ff0b821f340f787f50ff2478c3d288632e92344c0409597043600e43b057498bfe09e48f09747a53a3952ba2c5ff0b821f340f794a128aa34346ab8eb50072020495580dd0c921fd43b091e30f4a086cacb574387fe100413e855906760c946ab9741a7a2384ab9fc3ff080216942d385cd1b2e5cfc2ac8325061a384ab9fc3ff080609c413e82691be14d1e0f39346ae7b11e4153573b8b5e169c2f84313a72e0c4ab9cc75b2e6f131432246a183c61a82984c64901ba4c221c9c393062553362e394cca7c7014c11e85d300e6550c9f157358b9253dab90c0432e415cce3e6823d19554eae2be93ab0a495cbe3ae8412ae5b1b5494b572787ca5c62b8dcd2d2ad236b2aaec5a30b5e19e21c6c3bb0719099e133808f2ab9595639487350e42562c92f564f8b5a16d41888b3aac47595454555c381c65c6aa8cc72f2d760d7aa17c2951f3d4fce0cd82a6a6f718f4918527ba79e4fa4a6c520788061d6c3168738867f0dcc1e18665067d47be346835c9daf130c9bd4eab891256fa74ad5c30f6539ee20183fd2c8d38ee35a93389beb010cac78185025136869a28d1ba4c230e63ae85f2985b4e64a204af7806649ec3f949cd9dae27346d085cd185a170471d8d1b009218f457b87f910c647644e68da104e20a6475f8df495ef170457b89cd1b4249d461c4e3b985a128404c848095ef30b42508af6985b30b47554e1983e202043b04cd38d6a147a616cc2d139a36842e68211009211fa616c9cd1b424cbc6698033185a541423a8df51a363b5c04085c10502374e0668c4e8f1f040c3c7807498734cbc6694adf8ae215cc23749cd939a30e466949cd8b9200fc70c89cd0ada15cc56f8475098e3a5431d8ed70bfa185443487b52956374c6afc05d108d2b7e57b8eab0b9200fc4e68adf1d2a54146fa8ed7084a1fe4431863d1d7d2b7e57b8eab0ae656fc73d85c9007e27342428425285e1fd43ff88010f6a5464a5c8dd300ba176c1208e3b0276530456f8d5e9c3317244e6856d0ae61204263863b1a363b5c23f92ab2a0a1fe46fa88631d7d327e31d89a499271ad4b414c4fa76649d261cc243139a1724a178c2d8ae215cc226846f1cf52bde2b98eab0892115473d95bf19a52b7e1918e18939b0a1c76b49cb81ba192426848858b92115ca1747d3a40e081a31ac00f04a50e361b482f10d021b1c39e866515ee1f4c3ed838c8b174fa406495e2892715240ec92e0820f100c31a873880f71284083807b0406588a237c5d9087d05ae0b58c4e820f124c2b2856b08de30e42c5810700f620b635a932a9033004496244938ad615942378c3909261594237856b020e15a4632807b1032146c33b48198aca15ac2b48c650ca6193c56f46a187c64e4a2c5c46f0b1656fc2494693823a16160f0814a89bf2004219446f80f6172c250846f0b0a137c03d882d0df619e22c2c6930aca159c2c286a1103230b41b98bd2903311bc2c2869b09be01ec3a993248d43159c2b2869318a21614350869308de159c0d68565110a206464a48858e9e1d7464c888518591a8603d86630e2e1c443504885910a1fc4a188bd29033159c2b297268d2711bc3a885850d36137c349807a8b0b11bc26f807b0942161410187510d27041c338458588de1c94390871d00f6159c2b185652402325a26fc46f09be1d443ab881889bf137c03d865308de1c7c2b385690aca323c956846f00f61accb4286b30e9e19d226fc07b0ca611bc390871d094211a424b84df0f75160e0f084f888df01ec2508583139611bc2d386510ca6193c34989cd2e52161426f85010f7618ac5f746938b06159c2b2846918f511be4e585830aca12848f7869308de2404083863308d25cba237c1070942272c8f786930b06158c2b2890108dd1a4e20f841d0836593a237c633193e1a4c9ba85bb08de1eec0e78c930e7147be2c197289397272c2c1c5830ace15a4aba8c708b0714642c185672aea310a2c1d5752e6612848f781b900f6159c2b1972d0c56156c2c185cb27e619c2b99c4a1269d5be60b686df07515b5e1c08412aae7172c33c54218bb2516a9f9c68b0a02138c00a862b09422c442c54c938e4e13ec26f48198cea01ea2c1d6f10ca6193c0e58500820f172c03dc4a10b06041c03d881900f6324c3ad856b186e317c25989b2993f16bc2d9843d0d25324e03d9575020d313e0b3802889ab1354347812480f732442b2807b18891a4e3198497093a11bc0e4970b0b7501ee2c1807b0927114c2248e7480f7114c349843d092613ec083841f0b0601ec2b18c9f08aa333437885ef0be22dfe3aa87392dae4dd2378c62b16fd1a4e08385830ad2) (ReplayFast.packedGroup 6 0xe5c27c84f5029a06ec8e684e289f3047444a805f00f20104a848501028613e423e4da183ce36825bfc8950bb2516cb51805f00f20054a84841b2dae17a4764875516fe296a76bd5bf2d46225402f80791dae4fb4b234ed78bb2516cadf80450082004c9f49509054e0a8cb5e8bd7250e1694ba2821b072237c41c1489582c6017c03c8045008200ac1fe87cd2c8e225411a82710546368ca3482d1a9be361a0b1c163268a0b443aa893bad4624ea0b1c05f00f2058c53a89412cc20b3c52e97451575058e0b189f5148e591c3ae893b9276191252dc65709c524ee26095be82c7017c03c804500825d1c0b1893b1dae4b8415383df11a2296cb52974b955a0b3c53456a5ad4a1d14035842b2e9312c4b9f4a5b92662444498892b0a1e296aa07d46708fd4b86ba3805f00f2010402282d10546086ca3385ad08fa1304ad54ed7aea224f249dd7472e920b420b1c2d100be01e402280430082078498a82a7075e0fa4468974d0342058c49d875b281e3b5c28c94e292774b8449e893b0a865d2a970d75125c2150c55a82cf14dd5d3616893e90a825d2cba6974f2ea329c41678ab6ae9f07842ec945b2b561464a11574dad46017c03c80152a1224f4495892f0eb60e344968401023627c4abc8360ae974b84499892b1262143c1b9925aa5c30774ba586c725c20b3c5348a610962143c1b9938ca5c32ab453e850f0cca4b82ba5ca9f059e2992468c8d112854c561ee9314ad335a645715749ad465ce2ba3c05f00f25d160209709008a0a9c1eb821aae874cf44f449f18bc21a5ca2d49e5825206824f1c9e513e20e344f14aa195420e3456545918a321642ba0c1d90a8a4be2b9fc50f26f15b5e2f0868b28b55af6304839904dd5a8e31596bcad3324f41698a70ad1f0b6c55b48d194ee0b3c55e48c7a67a2442450c8d111420b3c46342c181120b02b33ca7d12560b3c5304b7396e6105a9dcd3c929b2599c22382bd0bc24ee2b45ca8312f20b845d4564da0ba400c1929028ac972a0c1728978ac83496c49e556b8e3e4982a5fc2e3132d52de16b82db157525564d0894105aa2552a5ac3552c81528e38e8660a92b149c2b0548d8a8a496aa39c5a528e5103e9ee840f0e712b3e56784ab15c5476e75f91db111919b6336866f0b754ae61f192b8a8cb12d43ce545f83c2057c0a65455938a2b5c1708c24a8930b941738ab0a86f100c060809503a5501653a82d312814f4e3a994bea7671c043ee53ab807210929abc1590d8a4eaa9a6d2ab00724eca916c28b24592db634585008f831f0413b47a18f420b2c4cfc2c9132d1e865b682e112c909de13b80390f4125ae44a899f12d52dce0dd82bc933f0b2c164899e92d725ac1708b72a447488c87153499262480e1b6892ca3cf2adc1b68a989d9f0a9c04582a085b34dbca9e82d92d45028601c808101421df43c391e30ffe094c2ca84249d930474345851b0a013b1691c953c97270dbc5c94eb583ba592a751d42309861464745d3b7278d395608d8fa89c270ebc1418fa09be31a5c9a64d978a4e57e26b3c1e72da130f61dd82f127a6501461e4d5783a605041ae4d138552565a50cc4892bc5281e2f496ec8fcb08c4961806105751e9624484428ec3194c290c52709c50f4e19283370676408a17bc2f706460cd489642f7a0920c7481642f58d1a480a0bfc157077a05fa13fc7592dad0946b479214843b16942da86788437004c020804526ad084e5038a212d162862052cec907fe100410e8ecf014a512470940a5843a3b3c10980a51b2e173c0e7c0490421029610d91e30f5602946f885c1007e09f40e7820a8437084c0528df1043a3b3c10d8d970b9e5d1c2ff87cd04fe0e1c15582508437084c04c80a51be217040fe803f04fa093c0e7820b0f621f9410d8171032e066472a8ec5070e0f4a10dc0a51be209f42e0803f039e082c3d78863042602640fe824f043a3b3c6c8827d0dc6479c72a83870dda52dc9538ec51d6a527c74541cf843a3b3c0e581cf037a071418b94b51c69084e0528df10bfe17043e68d1300720a0404082131b2e0bd40b894410efa1e148f187b304aa565c10d820a85eb02946f88d130426365c2908e5501020a0401c85ff0b821f341ff83fd1aae478c12a959704361e0c9a4421b83de0bdc17a87a504361d826abc3ff07fa217c6c887838dc60fba290d437063a478c3d592328427344c01c80a51be2087476785c10f0605c42908e5502ea084c6ab452185021f341ff83fd07de1b8c6c8852110bd1e0e14087cd28821df4290d1e308cb0aacacb40a5814a00e401f8d132946365a052cd671caa100c1ff94671d16087476785c10f063a8c68980a5264e365a052c083052a17f418e923326921eac3d991e50f0a11940528521077a5134a5b8eb49d47359c72a840307fe519c74585fd0f9a528c6d88d9704e20c74a2f8ec5046a525431e84791d451e0e6b38e5508060ffca338e8b1aae036c18f878301323666a51824e8f07344c14a808302ea1e0a6b3c40307fe519c10e8ecf1ace36648f3870108fd366610e8ecf08060ffca338e8b1ace344c6cc8d570396073c0de81c507fa05c40d087012dde38d4a2a827107d9515618c80db010600e43c1c0a50f06481407e51e787fe0ff41f74d999d160874767872d038a519429e8ec5289a3ad42919698843b17041ff84010806))))) (q (q (q (ReplayFast.packedGroup 6 0x2d415348c99192243a482c90511e5242e2d485b10be124162d485b1268a17c2464c54512192306868908b0636426245fd295098d22ce0dd9332914f1d4c1ed8aa32595202e40585470a92242a405c8c10a8622fa3dec11d09fd1eee22691988f131d6c9b4473b83d24dda387c6370e751a0e21686830a121c3a39dc41b083a032424f470b8e160b8416488a68e17228c16788c88bc3008400c807889c716dc2d48678887b18ac24b43a3883645b42268f6685bf22f4b6982df11e622cc05a82db11c10b7e9ca88b3016a241416f88e085d703243854289a9fe4a1407891f484930df4209416386fa1a341ae81b924c50556346835b0bb62cea093c37f275d02e6a8481630806516cb5184e302aa02e43aa873907465a9205cc12702c60554124945b2d464fb427196610806542402f80790082011405c81bb03ce05040f481e1028647e48e783a3242a1ce43a7828905d60fc47d042eb87223e82144c24b14a229744938a4f14b2277452f850f09620f243f090a7072229320aac5e113e256ac08ad1cf279102e602f8079002609240b1945b2d464fb427184032a1202e408a92432df90456493950908065a8c9f6805f00f2004c3de80430082598452f81150f76296208aca4f14ba29449f6850f281a04540e1858b0192294c175836327725a9a08ac8550fe221243ed811d080647e441491cf022a2934a5a93f106ba27741b1962e822b0edc0aa40b9aa12058c201945b2d46138c9f6805f00f2004c3de80450082049c1249661127602e49e480c907463a8c41487390e761d3c1448aad156e24c455e850f281221243ed8115153e384c0aac6c702a9045620196611052473c02f8079008a0474b5193ed2a1252d49f8839706ba569408a4289a8b65a8c0b184032a12138c05c93c907461ce43a79661019220a475191cf087a09249f6805f00f2004c3de893b008a047409382db126624f44a1850f078e17c42d2826d296a0e5c1ae8115828e429a05cc2492a12058c201945b2d46138c9f6805f00f2004c3de893b00860104b30806b0886578c2d6880b2df602e40e192430f76244c14482db126a24cc49e894309460452144caad156e24c455e81dd0f1212c41468289013a4bec4f38ab50aae0682489c2491276017c0b1836327722a7453e82db2405049e124816328b65a8c9f684e32cc2100ca84805f00d6049c9e4880b088602e40e181bb018201e42d685e10082010cb7d92430f761ef4489836327722b74b5382851276479c3c493489227244c5278a5114be297452982eb14b1244e14182851276244c4a4d68f127924eea5b89409227244c16d87891559244e49a89332c8a24c23dec75d2726103c93047bb8eb614645b042eb8a1e591499e83af033e2772093c2eb0f76049c01596c28f7717942de85f085d7516cb518163080654248e789f109c60e8c39c875d04920bac17dca4f14ba0dcc52442eb82c659848e7945b2d46100ca8489f109c60e8c39c874f0eba4fb498b8283050a0a1c17583ed1fb90bae1b1921507223f72093d45b2d46058c2019509239e27c427183a30e721d3c3ae92072cc2162c0938341262e092431d82a90f7604ec93982eb050e0a140fe8e13249e3f747e4832301b608243d587cb05f60e141f642eb827607f45288a59149e297c52e82070a1e1ebc99e87c713ba0bac25881472b9a2c6c49d47bba8b65a8c0b184032a12473c4f884e307461ce43a7875d2bc64c5c2f2858b04924fb4b30841b098248540fe942d0f764af43058391060a16ec5a08a4f14be297452485cb162909260b1945b2d46138cb3084032a1201ac21597450b16578c8e789f1024e0e8c39c92070e761d543a7875d04921ef432192bd0482255458d891305aa07fc4b949139296255c4a489511226143c99e4b1b83c24fc2124d45b2d465d14af18163080654248e789f109c60e8c39c86430eaa4af439d92072cc24fb40939317042a10ac03591cd0f7a588412447bd85ae0b8458b8b1f16360774ba44249ab3a01ac4aa961d129625244a8850f06ee4bf43de8248ac3b0b547d08993133a0e44287961d06b90e8e8e789f12d464fb430483a2ac57252c1708b1687475a8c9f69661080654241d153eda522355e2c582ba8747162c8e7812727da09b41cf83a31aad4c5e02096c2974b0f241094a21842628845d252e198460b844e151cd83ce1d742c1c37b24c106ae0f081aa89a34c5c26844e3a8b65d14b5195e309c6130432244e380be54240b1945b2d465d142c59661239e27c403c80412e2a049c9af95e32c56100cb9d8643054e1eec00a874f0eb6473424084e30ac24b842c18500ae9b2b0456a850f15b15d1e8af90c5065245e2ba2c1632d4b4f24adf5661a76e4f24a71562bad4658ac06495beac5747e49af8ed7239d516e0b185f30bb256fca2d93c9019218dc996962b26be3b5aabdd3452b6d4fb600996c287171b1c1c552e1802a004c0c5816e9daf3b2494292fe9b43411c855833b23092dfe5bf833705ed2dfe5bf900906423fe25bfc31f0672423a49dd57b14f60edc545480ba792560c15e45318e7214c452d445990161162410c8210975225612b821b87de0a9a0b1c05f00f2058c10d8a4712d64d14ba244f98a1e2f1a10dc05f00f201140218041002a1764adf945b023a3b5c5bf973b2e123684b2382a7054624ec10d871f0c86) (ReplayFast.packedGroup 6 0x6433652cb80324f2a503c019140d4ad600c9720a51700649ba52678032521a0b5c01902d5496600c96d8a44300649ce520d80325aaa903c0192dd9057e00c815ea407006493351fb80325c428eac0192e19474e00c9616a3a300649d04633803218ca540c01915013dbe00c8f6ea38f00649dd5183803249628a8c0192569437e00c93b0a16b00648fd502580324bca7d5c01924413e7600c928a835300640d446cf80321b3a7bbc01923a53db600c91d09d6300648ea4029803200a22ddc0190b753a1674291c6909f006420189b7109e4f92756c63d29bd3aa67ce8faa9d4b1b9c30b4e9f85620a8c3e24e85850a0a1c7f94e6d8076102632584089c9f170493e48d391a611f2706c1c526d1370e2e09316920f1a044834daf880a28826c6c3df27112dfe1d78b7e9acf00e42114d4f8e6e595226ac5af09a92fbe01f94aa85e7043c17948dd8b962fba247c1e9091d16e604588dc860f16e4183489b82ca226a4f8c03f13e109263ac82489a1752c4b99439381e20e4a663c037299931ae2e294f696871d7490b4ab986f6359a4d6c56d240d243e0b38ab88b53022c2d4490b80f6353a482c07b198d240e03d8ea8920301ec6e148ff80f6383247cc07b1b1923d603d8d0a91e701ec75648ed80f63a12475c07b1d3d239603d8eb091c701ec73648e180f63a9246fc019055222d498146a383b24be20d9c50d0365123e24786a291bb597c38948db86e659ba46cc2711359235614d9618860f1a4418348d38902155c23848cf8b82184238dc73f0e3522ee03d8e4e914b00e4a2047ad8f5a229445a48b7823a5b9245ac8e303ee07e494885ab0b6617ba458c9011176151447f48afa16a42aa455d18321520c9489448a98c620afa451c3810ce9226e18183ac9017250449c850b1279202627a93b68ed300f42e294528e1f0ea41d286092a811aae35586b30e711c2e31695188bc300f43b484268b6f310c5fb8c4b188230f45ee45b1976612c44bc44e38376070c0d081a3015e0fb220fcc6b083b115c229844b1ed9106e00c86d90dba5c32204c3251b5d0f4e0ec81d703aa2672013d455289252fc49b4019920a009c00c82e711510e8e2e28426804f242c27185e111ea009c28e8019095e106a013c02711ea138c2f083d307461024485813d028e1ad4997942a883712cc45b43d392161afc22683d2804f138c2f0890b0a3a006431d84c70e1e23944824021a6be070c44d40198836009c2d888ab120a16dc45888af0032008403c83a30942242c271841f1d9222d4342880888373ddc38543a389c61074204890b08361afc1d18f4e8e17009c46788a311a6242c20f8ec911b24d1446d88dd11e61a0c2db88d48b63009c48584e3083e01ac20e8ec90a3a16c446f88cf11b6237446988a30d06202c46a45b18042009c2d8823111c21c2c7bb88ae91c3242c271806b0d7e1072385c23d0812106c22690de8b6f1c3c38545a985364f721e9c409083611548a843a388923d4a16fd56f1eb1009e271802100322d0c96588f50042006403c82df12160bd4980862d0a3a1d54346837f25fe046c20084090b6e009c20d92cf25ba1ce4188920d11d6490c1ca856107a6455c81d83a3067223b216fc0270032043448582f526021c3c28e92ff120a16dc01385a900320c4410882df0812138c48188f911c2409447648eb8d6a242a16fc171004e0f7412b82df1b6a0a7a46cc90b09c6008400c93b8917311e40cf440b83d2156c9bb44099216480c20588a308120b8c45c440b85c22362204c90b0eaa138c00c802111d601e420e870b0e1e102c204841f114622c4764851d048e22d445b842d121e4de29dcc0790a3a1072475c8d3120a0dc447553af8c9236ba8d1c68d06bd45c61ec8414a02f1fd49074ff78daa0f7c9714e13a3461ba48b84c0983c2067a483c36f2b8923f67fb9017064a407a271c50727da302428384e311fa384c48148fd920e23f2604d3af11f9241e47a850d120d2b760f0819f11ef07040a64835a65e053a28ac515106a108a271cadd09c522f611a8f268abb1e7c60444e3a96a23f427193b90aba22f2271c4e311ee143447a48f789c652d4b4988f689c754240b880270032241c2ad84e311da0434a535509a96a4ee447e54b58a0e4fb2a53c5070b6e009c20d81e9024e0c3c47a945b8896254a922c2432489503636287410ddd4fb620d841f0f794ee648193af8a1223d29b4c1c70e7141b6120823b20d94d262e4963486b71a341ad5317889212149d5880d29854bf60b083a4a5f715a42b384d2a59701e420e52bd8b92529a5d2c337066a4172510cba51441480e9a288f28bc3178420e511fa23e0c948b251e78d6e557a8cac0310b86524c10351898ba61f4a20ec41d115e3ddc469516da14e090c7b24f7785c22412751c0cd0106170462744138eb2104a20ecadd08392d0e2d485b10bdd10765a1841b266e16a42d8841d0bde18ec8ca82871d461134a6f91889d471074a6f8f769c271d5c9b34b43806600fc78c4add8b5200641084aa38b8249d252fc32525652936b058235168527c62e4820692af48e4213493b8e4e1c7436046018ba65a32042c0850c025a5a3b7d1f70ede54f2464c7270e09230e2268fde9017130420d841d08790f4e40588c911850bde1e982f6926b0d4c118491383ce0dec08d956b06b9243e2509216921b)) (q (ReplayFast.packedGroup 6 0x56c0428b3f178d0216042815b034a3a7421881af04e20cec8f98d8a834b056c04284310a82071c0df833f034206bc0b895052a7616d496983e7034a03746f7827d1d790f9e2a081c7037e0cfc0d080b1035e09c4a9d85a523b2056c391872b0e0611d46d38d8f1b5a1b9c63084dc834b00f42e496430ffe1e5c082833b2ada09f476f415b8a82071c0df833f03420694a768431035e15cc22e84dd0b4215dc0ad82872a6654ec23a821d1d5e0f9c4cb84ab182d15de2a081c7037e0cfc0d081a52a22117426e80851b1654ec23a85a50b6a363c33b85770d6a366a26ec1af034a15b452a445d8a82071c0df833f03420694a888085035e09c41d7856d0dc60874a9d8d8b1d32117413e8bc71bda57d4b0b4085886215040e381bf067e068405881af034a15bc3f484dd2a2220744e085a10dc6087416d8c211b4e235401e85c1085202146b944dd96321fa42a081c7037e0cfc0d081a50e561c8c2b78b3109ba2cfe5e285430e062f32598c7e908b606bc0d28b311b5a584c2d086e71b4d2cc62a081c7037e0cfc0d0932903492c663f4845b0a82071c0df833f0342069439587230ada15bc5e38c7b0a46207426e8ec32a661c0c3738c8689bb15c42b784dd27be582a40ec7e908b615040e381bf067e06840d294ed2a22584a3f4c1af034a2c642d08b19086206bc0d2856d14aa056c3f483e7179a07fc56d47e9975207fc558415b82b60b6c4bc415b875e0cbc191881d0fd21f6c0ad82db13920f844c64a559386321c1f38a54963306bc2b6845d178e07fc56a4a5585b6308a22ec1af0ade150c58c44318a82071c0df833f034206bc0d2856f0862355422e95111a5a29546a6852316332f140ff8ad294ab541469b827d1ac916862b789c119020f9c16d8c2088bb0cfc2188d550a821cac391856f1ad611746a685231aca1c0ca87445d867e35ac2a081c7037e068439587230ada11d46b287031aa21b9c6308c86886315040e381bf067e068405881af04e215b42b8856f0ae653e4b6484dd251234ec6b586470b6a169c6a481f32a7647646a695691a5a2f0c5e38bc5177a171c2a1843108ba16823efc5c52632590a3a5c56d0ae24d6c28786cd8a1a31ca342c6470c92192c9698e10867f06bc0d2819704e249dc2a0847f2a0a21ea110cd17050a366a100c6b525ed06be0d285410ada15c40df856f0ae606bc63d8b3118b631c49ec83e307d22ff45e28c211902077c61d8be515a60dc41008c7f05ea0dfc10a9545085a310a100c1df0a1619fc11041af834a0ebc2a0856d037e071c100833f0fbe2ce405a93d907c606846018bcd185206bc1b88ada835f30a42b88c79179a1d2c36681df035e2fac0e68731103a1fa43ed815b05de0d741b092ff0d0a142c64647df834a0fa41f384179632253c1708a54867f2ccc1f48c86840306941d781710a8215b42b881bf038e150c5998c73016a4f641f181a117fe2f1c61180f7082e30f45f3833f0ae215cc982821529d615b45e387df1ce653942918e6b258e541456a95251bd639fc100951a8fbf15c42b68c730ae631742168c448f9f38442748e06867f07342b6873106c20bbc0ad87df0f9e0cfc17a8c848d0b0d2c963813f1b3655fc35b8674882f15b41b88ad4834b15040df81c70ade069405a96190d0a105c59c85431661105e0e38541037e06940d196192c6a1a14a7a8b3f0e462f4c2a18bcd077e105c6144bd38ade32041e68bc4967f53ac2b785731ca6394423a8e4d1cc2148ca898c5b190251743738e031cce03a48e1867506fe310ca83842d1c911a16b1a81c70a8206fc0d280b50ada15bc59f8c9917a6394423a86851c9932662b68b3297a75864b0e856d2c5d2cfeb1a96190a8206fc0e381a329d6069405a856d1ca63a8459f84752a661bb46434b3f8ada15bc59f8c99079a2f4ab1ad61918c215b42b98c5d2c3231842b689c3094e3112b17c3cd178d58762b68c8698c315ccb0e854318c212ac4e4561d8ade15cc4e084ab18b558662a0872b0e461c1a342c52318f506be342836505e206bc20656179c9a382c0cb83231a99584e6c585231b2955feabf8ed2aa4f366ca938d2cac1715c42b794eb29f25b24b8d55ab803601e2ad2c28d0c7d55fe1928e14aadf38741938edeaad73b0c19d8d94aad355a46b58d2d064a34eaab4d5691c420c8c6d6551986fe0bd42ed9353045e053c8e09280aa134094322508da11a0cecb314a71859e0b8453854cda7d24f3aa5fc29b032647c2a5ac33326114e2606e84cea4371714373921b254904869c4812109fd479e2e591e6914349442c745ab8b564d1445a82a9114152c631584c30c8952ae19d9020a94f1b4cb09548789861d6c8fe48ad8d6e34ba450d48711420b244565487916a0aa416588a0a8bf07140de96e6a8ab3db40a5545380ce55faa24d0df03414fb604b860b04d54f2e0f0885d033d4eee0cc82a6a10742b41939082a773031c0145321875a074c1579320a7630b6c49953a1a7d2126caf142dd895a0b729cec287280d3a5614280cd00623a5460e538989fa4f3c347830e8b5716cc2d585f0a6f33e1422a91a8a6ef17a420d928b02dd4dd678c80332196537c85c536984a2578ca6c531787d2069a981c5db03ee172c35892012de24c0630485baa5f3176c2f752f3805e01d22eec5dd2dc508861b982212861006600c945e8cdb) (q (ReplayFast.packedGroup 6 0x30ac1af4807847e07340df880706420c7c18e8bfd125235ec9978151100e0c7c18e832104022ff664c8d6a92531adc97b81cd037e24a4963943b029524a635b8d2d1b3604ec657856d0ae22b7c9ad84511b09201e177823f039a06fc49480f7064e201c712944b1cce50eca85814a900f24a4191832705de08fc0e881cd037e071c3988bfd06ba39146bd85cf040238d44038db719c75bcc0088210900f08fc9978cbb29da38cc56f8e2b08a2201a5fecbfd125131e693c92f297fb0c9c07b82ef17fa4cbc2e691f32dee4a741088271002231fc6718c791a4d338e04289cd039a06fc70d814a98f303dc6e7956f1bf6337461885c10102374a5fec0f705de02145fe89cc944f5cec339492985de08fc04289cd07ce289c6a0892917fb5bbcab449298e6a074499785cd23e65bdc654929d17fa0aec69b8ce3055608f40668928944f08fc63c8a27258e35ea730c00f08c9289e04289cd2a0231e464c92c7144e28e26aacadf1b09289e963813b195e53ac6ca8457006656543fa87ff10461decab39525042a0144513807499334b1c6d64c79864a02144e69501047e3914177813b17a602144e69501027e3b4c76f828718db090c4424c61827632ba51cc23f2a4d0f9e6a283e714724b1c6bf43e79a8a08fc712813f1cb24b1c35b8d7f027632fc12183e6847f08fc2e6928318c10b0e04282c3139931861b181cd193208fa618ccdd089a3a0a5fec5cd0e6a07446998d450bb60a5c10882bb167f00441174315810a273494d86770caa380a11fc23f062a080459f8bfc862b08fc2e58363010a273439581cd038e1cc418a950114060d741af86552a3e30ae2fa85db0b760eac35a82632a312cfe283823f06c607340df85cb029a08fc1b18085139a1cac0e681c70e620c54a808a0306ba0d7c32a85f52a3e176c2dd951904c60eaa11fc3630e4606fc9309289047e0d8c63c837106ea1cc4391813d0d8239842b6857118565814618445d9b2a13a4a92423fa51231840748c7906ea02144e68c6d1b5a32bc196823f1afe066c22e41a586c6069222ec085139a15b42b78561021a1b8c0158b3f08b931b6198824519b911766d6845d18d931e604289cd1aaa46549448c6101d231e46d69525065a35fc0cd8eaf027a0434657802b00a62cfca0d4eafa32a4a2404289cd18f236b41968d7f0336318407483631d5d31e68ca928918c203a404289cd1aaa0d8c19883292a46399c0cd8c791d5f07340df8eae98f302144e6813d1b6a337476f8d2705261134a034c6198c231e4710519584020d8c0e681bf2a9235541b18731039a46541af85db1406172c1ae86550b7602144e694ed0e5615c40e3930d1b36365469695252a0203a4a8f84e91afe36d41d58da719d2097c14a8a56a61b15c42b983630e6207348ca835f260a0d7432a83292ae602144e694ed0ae21c0472c8e491ca613a4568519586c607340df8315029935561b18085139a46546aa92890e024c34197831725a634ea986c363232a355404289cd25121c0469683191aee4b4e32a9572a5134a246d683331a594a2619783311ad546561b18731039a08541af81ef010a27342b6856f062a318456f919506620ca47108e831cce03a49e885d30b92066c18783910ac23b7c3238dfb0dc617fc13e9234a32b0c546308085139a36b46bb832d01d24f446bf8db5070a0e446748d730f7e369a757c10d0086054218ac363010a27348e195012a7e35dc18a8d7e9cc33b4c1988d9a9ca311046614ded864e4c326f5c0f70291376e9978da696bb090ca0347f396ba1fca6e7c03d006632a26c7c27d1b2135566aa8d8f1a820ca46a24d8f865e0cd47124d559af634b41958d7e993306fca234c7f8ae215cc2204c79866235da630c31b062e36b2439c23d2949201e2748ad3100e21ca621c2a70546097c1f74c3b850e090c8ca4c23889611346674bfd9b360cbc6ad4beba4fe39ca5f3c38107dd28e651c8e67063a38825f2c9b700512f4e66e8325196d13962728470967f54942268cae966332fc2268e489633547c0d04b05999e32d46658ad389d2493252acdcf199e08e4a034a419ade369c6c28ce91b2a366c95584e92a6d28e619283371c05289e5138caf046a32d2513c23d048635ba46acb05160e150c58448b18ade15c4ab4927f2ad6355240ec6490c9610c62188d948fd317f42ff8d8b2a0a35ca2d0c5710ade382c93f8e888aef15c42b78e1d24fe3af22a2c66b0b3a478226ed64326da4d2222ec6470c9253bc6ca4431a9f235da19fd497241d06960e681bf02a1056ea1c9348810b0cfc04281a50b9610c410a81d10e6a0af439181bf24c21e82042c1a509ba15140ad86b508ba02140e687230ada06fc2b79261144e05341b880432e2636da2a2c1a52e7634ba26ec1a50b96137465a854508631adc2184545834a172c97a81a5039a06fc6ed44dd834a07340df845d1bb611740d285cb0ada15bc04288b1039a06fc39892dd264e17d41ae84dd0bb608c4008801b25ee474a26ecdb7048a35ba22ec1a50d6e172c218c677034a1adcb9d433f810a15b42b7833e87cf15b42b88ac2867f27ac56a854515a506be7058e0f090a381a0d2c1a50a821cac3918702834b021452080850ada15bc0d28a39147506962b6856f0a92151c63d415b810a15b42b78bc7178a151450640858a821cac391856d0ade) (ReplayFast.packedGroup 6 0xd8c0e681bf02a21e6434d82c3195e037c56f86b51b0a36b440e844d2d351e66161856d0e622b7c3cc8d2d29d65a0a3ccc1c706c6551a18acafd24b62c1a11fd7350ffe1ed414294b8838f08fc18a81c68977021423c89cc88a3021423b89cc85b30b6416b84ba847f08fc228474b84864dba228c2c31b36333c2648243067b037c9b7423f838e1144264823f19ba15b42b886b726b508fe0e681bf0296198ca758ccb0c921d2c11f82c3195e00fc19e474b8d361d2a11fc44b047d1cae6ca94eb1a591146228866781be2eca228c451047d071e0e681bf1bd60b0c6bd8cbb03a207342b68571037e071c3338e350a3e3504a758e330062037c34d86b515be39147158649089a4aca391c5c51bd90b0e96382c325b9199e0e681bf0a0e05422b1c377143d157606f96a089932b7c26444cf8d7e052a264cc23047e39da19ec0df25663372161d2c7039a06fc18a814a81bf037c99782c301be4b1caa940df81be0b0e16183158ada15c435f851e847f2b7c22b8cc281bf037c04289cd039a06fc2b1814b0336133c161823f062a03a4086801109920cf463f8d84899315c42b984571ca10cf663f94d5198650746de4315899e158c18a88071aee2f4c6d98457283908fe0e681bf0ac6052c26784c90cce037c04289cd033603dc26483af100e08fc2b685710ade365419e84e90fa231c4639855d146d199e61180df010a27340e681bf0296066c07b8723085615bc2b68085139a1584371831501be0ebc40385710ae638845e987cf0d0a171c029927d2b2a31c462c8c73146e1fec255815910d65d043a286668e47308c2b7856d01be02144e681cd037e052c0cd85610dc60b0c0748db5021a0044a6a87230e560a4c652941d19dd1cae66c941d1bb11c8e18a872319b21e646ec4723807e308c3958723194a1e6611c88848e57377c65a8dcb00a6565427492290fea1664aee4723984654f41f387f50472200458244cf8ac6037c1618807010a273470a8d9b099e356c0cd80e91b6a04347668d1700220a4c63f94d51cee308c52a456385861c8c2b1813b1ab5158e3958723062a0b0c2b987992ad234b4adf85131a9234cc02b85d30ac600fcaef93fe8f3304ec161472b858604ec3918d5b062a15cc45884e92b7e3522391c4c9062a15ccab584cf2b7e1c8c2748e8306763612391c5711882158e2b8856d18e615cc62c80df075e0b0c11f80850946143c58e8c770702307a267c3151da60cec6cd43e78526501a18ac0df010a2734b7782c281bf037c2e582c3062a1adc39188070bea512c09d8d3a862b037c1618807062a1efc65b431581be1c8c16188070d6e172c18a85f51aed0c56121831501be172c16186b7100e133c07b85f507ce38741488884899f32c418ac0df0b960b0c35b8807062a17d419a8e15027e34ea06fc7230586037c6d68e67066a35ac2678ed3050604ec66e888501be1c8c1218dac899f35ac09f82c281bf1c8c16180df1afe0cec6a284cf027e3962267c0df0e4635fc19d8d45058604ec267451380ba5352267c0df197e115caca87ff0ef61c8c6bf80310ae215cc22e8db9260a4914724445d8062014411c807481bf1c8c19b83391a5a201c6bb82c31472133c3fa880108ba35bc2ed834b25aa037a267c2c32b2a318222ec723066e0ce451c872b0ae6037cadf8d8508962b4a06fc3370e4632bc06f872a85e7014411e807481bf0cdc01983391a5a201c6bb80e91936192426482c3047e02144e6856d0ae2158c6da8ce92a4e565422b87f50ffe1fec40088230ef620dc45695251ade11740298513069623ec5f184cf086a31cc07080710d02037c17980bd03ba1e62456cad31aa91cae39184c91b2a3b0c19b8e5289931324a7694eb11611c8e40387230e5653b4452d4f91c411cae39188070e5638847088e032876173c65b92c7100e34ec01780dd23e608441388011009231fc67b8e0702ea113402988a51bc654147058ea31c391cae39192c70e56071c456892907564cbc2e691f30422373c1388011002a012463f94ff1d0635ac7618d271bf6337402980dd02ea229670c877d114924a6938824b0e464b1c99785cd23e608446e78271002231fc494956d1a4e337476f8c311d4524a63df82c2915b1c8c1618e670f7f19544564723a58e15c42b787bf24fe1c8a3dfc8071c060ce469d47238b9a08440088c7f009247cc138932f258e373c39183391ca632fc67f8e49166203742e28053084e1fd43ff87871c3237a4a8294c91c991c8e2e68211002231fc8f98271265e4b1c6e78d45195235242e2844d084e1fe44318d650b8a1ba4ad08d912a710b0e11f89291c8a0b0c7128337067235ec9638d40858708fc7208723037e498459f8de7010a27344948e45058635ec19d8d4103362ff467d82a30f7e0e141f54bfd847e0b0c6bd88071bfe24a4722833b1a8203a40428db513992cfe11f89291c8a0b0c6bd833b1a82201c6ff83912a3a16bc39881cd27a20d7ca828e2f010a27340cd80e90e6a1c8c0df926107d60a6c67d8e411d2a32ec021805d238e4d4a161d6f7047e4cbc65d88071bfe0b0c6a0802f0ade15c493f8e3301ba173494e8cfb0e6a07446f38e4105762ff46db85db167e08425fec08103e201447304929839a06fc4948201029924a62e5823f100e37fc32a81fb010a273439581cd038e1cc4a8091c32a3e)))) (q (q (ReplayFast.packedGroup 6 0x540a2c6d2df08f9154e15781d08a570e4494245298ea2154c2c644fb89f614a429581d3112e569a2adc7510ab6163253cc06500c2074252dc29929f51c8e224872294ab19249c44a419b424dba51cc5c5263d28de19395a293cb214c94c83a2939b177c6ab93e89253166c0c081d091f71a2c28d86c0918b024c0e844938d8e0ef424948b183c605841ec819e915b0ff40b185a10ade4c02327c6712636193c32886410c86074a102c5c30409229654e8a7917960db453e4085810a4c8244bc08528a5213e04293028bbb02142ee481f810a5122355c0850d5520760429706900f021442747f7810a50da160c08505811fce04289e48a63021429847e9810a296a3efc0851635103e042840e8033021400c47d1810a47b23e7c0852989099e0428266862702141894107810a041a39cc0851be91cd604296fe8e630214abc472b810a5a020afc08502bd1a1604295f6811302140444657810a195a334c0852de1199e04293348b430214b87459b810a563a094c085025115de04291ba8ae70214ac54571810a490a2b7c085272d15b604293f08abb02148c144bb810a437a02dc08500b50ad604282b4890b02149154463810a225a228c08525a110de04288c48863021494342d9810a3e7213bc085240108fe0429256844302149084201810a47aa072c08501c9074e042873883a302140e941cd83c226e40a641af85920b2c4cc41a5a40e1b0206fc08528a6110a042c573034a07340d78085013200e4adf80df03a21f446968d8529d619a42248dc3251e362c52087f52a0a1efc8f18d131ae5074606f8ddb0349037e04280df047d0216100845105b209dc0e681a50ae656fc042844908a604f473b40858ae60694adf845105b209dca75803f0082037c39a936f27fe1fd43e580851ce608d46de81f700ba4cb43df83412b860744703408585b200fc9ff87f50f96200406f936f08a209dca7581a5010a3a242188dc1046e2b4c1104431a9d6114474481a50082037c39a81f700ba4cb43df83412b86382c0e8c0e917c9021616c803f27fe1fd440080df2d3e0734a958085050e3762042c2d901be5a7c138845104ee069439a81d10f7e0aec0d28085139a066402091f084ef17240d781cd034a037c2b98d4d2b7e09dc6a442d9835e0b642e085c51aca369c9938ede85b307340d285732b7e0b64224843685b315cc0d295bf08a201040d781cd01be1cd416c932d0f7e0d042188d851b1634b43958421090a1fd43e591e52b86518c6bb8d7301d2022c92c4431834a1efc39a81d124e20aea16cc573034a56fc21882d9086f1f446c244318fa235ba16cc4510fa207346c58421247254aa100c1a50f9e0804690427789ba1564b218449090a1fdc40f82d88403073425080df0ab209f43338cf2835f037c01e81af01ba08043f941af8ae60694adf8201007a073406f84370b824a3c3fa91e504ee06bca768e731d1212142fe8463001a4b9a0d7c277007a080421b928f0fea06bc74e8ec30862229213bc03d0402073421b928f0ffe1e1c0d7845b08a212ecab682771a4d12ee2289505007a08040e68437251e1ffc3c394ed1bde09dc6884437835e12ec76f443181b607340d78573034a56fc74184850402037c40087cb23ca54ac21b8ddf08620bf225dd4ed1d7910de2ce859b086d10c61a0932c835f12ec0d7856d0aed06be2e28201007a109c3fa91e50ae60694adf85710ade157425d84310ada06bc22894e8835f073425085710ade1684a3181af090a2faa2b6c2010e4510c61008723086110de2318009086d10c625d85c5040200f421387ff0f6a037c2188287297110c60e684a10ada541423e9271086112ee2e284ba8abb1714100803d084e1ffc3da81ed0aba02640e684a10ada199ea82847c8adb06949978d728abb1714100803d084e1fe44318573039a15b464f922e897708042ae42219d1e051c7174201807a07340d280df0ae215bc2b9844908a6538c73b82011d06483c73187ff1c0e1e5c93f948b1ce507360e681a5044209c4ace84bb0cce34841438ce88ccf069411082712b3a0a141468da68443199c0e6c7df1aa208840d2814704023acc2e2803d1c62037c0e6873125ee1a6c9848ea129f2383c1ae86850f2a4cb41a18dc48fbf19a41104667810a273433387df08e63a623efc1a501be15643ef932f0fd11f7e25d82210ae6199c3ef92ab0ff2218c2e08085139a185431d95c08fbf02144e684731a11199e25d81a501be156433387cfa65e33a2333c0df0ab200e40d2856d0ae6131c31d94df1bb508863338ea709761f3c0d282712b3a08823e7c1a50cce037c2ac87ce8fa34cbc0d247cfa65e366a333c7cf0896199a3e7c1a5010a27342b995bf1cde12ec68184731cd639fc95585c1034a15ccadf80df0ada1ffc3fc87b510c648cc6c2959d04e252023dfc05d26a11e661e48b1c8cd304f40d244c9a47a48c219ec4b515990b0e2d785a70bdd071e5dc850b176906fe2848c76834b15b42b881bf19a606920dfc1c706c607340df8151067a337416180df0ada15c43cc94eb1996147c324869b0fbd0cf619e81a50992071c161824500620d8c06f856d0ae2147c34d92dd15be53ac61885c704121ec443586690c921134739433d838e0b0c122833c8993071c161824501be0804264936e8f33071c1b192dc834b06940e342c3838e) (ReplayFast.packedGroup 6 0x11347e74275811e032a139d3ed08f90926096813903a1040e7ec80d1019a3d82032c5e31269018e3d6827104ea09cc22e88af01160a0c03285230516018c0818f1280c709c413a827305060194124852305164f2422b844d1482427cb7a85d9087e131c03185170e25148e13a806504e2117414188af011609cc3d685231e3a040e08187532b8d148e138827504e61174457808b0506019412493c908ae113452090b32dea176496284c700c657f400892550b1215b405b424984e20a0c13a8065279222fc8fc81bb272634ea081c1c318224f92032c27108ba0a0c457808b04e609d420187ad055e0ac4032876f0492040c855803d1aae3c4c22b844d1482427c4048a192bc642948508483254a1fd48f2950d2b71040e124827104ea100c22e88af055e01943b782b10506022c13987ad051600f46ab8f1d08ae113452090b3101228649db95e3218e42ec26080dd09ce582484d832b02061e3423c8823219e148c266424984e209d4201845d115e0abc032876f0506022c139891d2156170401e88d90c76176c4d2939508f202dc85484750022109485082310ff217f4124886325ea18442e586e721592696139891d04e21eb413a845d115e022c15782b11aae3c4c46c82832156170420180650ede354401e84c1084a578c3ff909f0ef6555248ec27104ea100c22e88af055e01943b7828304e60a2c46c8d3b272a11e4867817913d20b5c48e4807846248847bb81d085071174457808b04ea100c1388d270506010440393c927ca07944d291f9038606ec3334d6b803a4962403c45d05060104457808b04ea1eb413882af0562201a6add70904d90a0e6938275050635ac5a18d5b1a7535ae13a93c9134a4a5444c4d2784e6428c14590c2850722bc1398275056235ac3228b430e9e356c6a882831e26349c851428385163c7486180d50505356e1398d5a9adf170441092749ad709cc46c8d5b9ab60a2c78984552145356e78e84552185355656682d505ae34deb3884a31329290613990cb0516429a457c2731a6e22ba4d8d5930bc21ffc005877b25e51dbe139900705163ff2032c08b00ca4ef226ecb67200111761398fa0850726c41e3899284e70a1c1418273220a0a147ee827504e2117426e90e7046a439c9e4876f1ed2113422a845722de45dc8be85d908865bd4afe80630022495426391f10b1215b23b7c2a92b7e45bc8fb92190f71137604584030f5a0abc1588d571ed2500c2ed808b089a115422b916f22ee45f4af195fd090a411c2e484c109ba58246ad445d850e0a0c1399105050a3f7413a82a904e229049e490e7046a35543b78f69117e5bd48b791f70f721de422e4d55a2ee439c11a93c9055217243b78f6900a20354a41476fab7e1dbc8b74a418116100c3d682af0562355ca01936f011635540328a41109e35962e592f49a4f03544994c1188f2349a45fc8bf1821356e197914c9aaf0104403c05d27ca07844034065811612140c680650ab9355605b93bd002a411c6d0832f06464534ab0912a9a7734ec6a8c2d505ae264a6a6c33b26dd35260f088289a8b453c19d902e9a8303a464c4d3ba7622ab2184c3090b75327e64f91789a5b45a42268f609a4f01040dd88df0212068a688d20705b11d4e02093e51eda1f7a389c9f5057909e63a98b7284eb09e41458d2d1a223e84138827520fa55042d685a50e26368c69342799a5a34447d08271215609e483a95410b5a16943898d7d1a4d34de13a828b20f934ce0a0812f03a134b6142828704e60a0c6888271220a39747ee87132a8216b42d28d278c1210c42f84d21802a326268bc3332159344e0a1813103a1344613896472e5e56f2684d22103a1340e074802899ff1b3c3814b0fa51631da3c9c5ab016e3db43c94951961e2be457e836d179521364a8884c99f74f343794cf785720b1a679c32f048250a2677c71f0e5e19125b3c32f066643121afd1a306be175c2f54b4b8dda1bac8d84b2985960b845a54b2392d20b244ce495192a22ca4591495196ce129c597484d909a2542594c4ab165133a62e3803b29cd337691e8ea499b3170c2e3906299a718f47524ccf806e531a665c7330e4a1b02092c68b0249071e0e38bca998702540488128997f1d749a34cbb8eba17c42ea864486931a041a44cb78c4e191265ad097046a438a658d0bf23560c9489b4cafa12a08d48704ca98be64d14a3b4939927a24cc2848938994b08ec120906a92c325844c982c91265327e19d904299370cec8bf4c998ade0c3a63fd22505ea175c2f8401f803a007c00d85e726ed14d629a8c778c0e11c2637c6ed0c2d318686190c10dda428a61fc93309562afa605cc0b132526f661f89bd18de129c4eb49bd896226f261fc9b1187e12ac62b4c59873e0a92618c2cb05c22dba615c6d302dd308e2f897090ae60ffc1374aefabd22bba581cb0315fd2ff6262873b0be52fae1ff841b03a5071e0e3850f0a1a2f3a5f2c16900512f8e1fe875d0ae52f4e0e9870307fe0fba596d64d06760c8c89e4b279f6a08dc7e846f38de62cb4593850b16512c0e583850916052b369b884a709622b325dace3725e92cfe22a8243273901de1238076966300b4a1e436f9eca11348b54349842e0dbc1a44b1b83764daa582c4010236074256fc74503ba01b4b9f42f785ee420c7fe4ad3a4ce1b2a26ac43f09aa)) (q (ReplayFast.packedGroup 6 0x498406081472e120a140ff8e8510f639643e7808f2cae09b406483db2dea369cb8241ff80c60214143934504e227d43ae80c12e1247341fe81e724c20a3406296f32df60f6c9488e2f050a04fc0a38611055a5c1416a94d103fe2b0216aca7f05ae25d2156c08507fa018c0f3875d24c20304099808904e24d144fa8287239a1914b84828d018a5bcc948840f0cfa5bec1ec8e2f27860324b7a8285027e051c25083630c2237fc5e58a8305ae25f49768916851b1f3c72c9332850f1844042934504e21d7406097092a82473496181e724c2051c6cd8e1b12990a163ae83fd1c76380c37b8be281830ab404291cd04e2018c2d58611018221ec0f3875d24c24d144fa8e450bae1c9c8e483fd2e125cec2f88e591c821a642e586850aee0e141c883db09ce3a1406496f5050a0a3409d82872e090a16308803d251a483c3fa880105aa112c9268faf050a419a16acfc3050a4212156c0c10c2209c4042934513ea1d7403183fd03ce473443d839917c6074cb84973b2cae39646fd40c184e202149a289f50eba079c93083fd00c603044db954f05590b1630d814a855b5c246b293331cb21a12060c085239a4b0c9a281e707fa018c1389709058a550406080412be2199a060c61120f609c404293450eba018c1438d9b0bb2117470d819d032e1a4cab88ac2810b18442d5806304e2591c201862d010a179c3aa85e9055a21ec16d82d50d5a1f4406083f127ba395415781e111890b6e2f487550bce1abc16c8beb07d90b56308827100c6591c04282ad10f634ec3aa85e70c5a100c16a91f9109e1b0447d868d2dba4b546d342d5837607240628151029a010c03c42ad8c5a100c4db954f055a1afc6f68e491bde4cca156c62d136e553c2018d650f26385499940858c22021443d89891aae051c13896470806018cb848d3b1cb21f3c06496f51b4d02164c48d57028a04fc099814704e2591c31684030c22018c69d82ad0bb636cc71d94d500ca021432181d30b5227346ff82db05ae0b544b94085a7d619143a783f307da061c04242ad84e2591c3c4806304e2591c94885a92e125bec9e495db1a76355c283898906c625543168403075e25246aa95cd1c9a190c23c847503a615cc29e867d1c76571492082ac9c9b09c4b23929100c60e444c4862d0c8a1c7c6efce350705355e3088d572392255469d850f1c4225226abc27100c6591c31689b72a9e262430885ab2e1234ec6b2933323f253742ed8d570c361f7c6ef4d6583760724062884702952626308827100c6591c726887b13120abc6b284032e1239646898e509cb3024caec4e518c2234ec13896471dc6369c22a96f509824df24c4c2712c8e18440318e4d168221ecb8496fb07224bc445282d713113596308827100c6591c7268b4112aa4724728869d1aca3a12729c0b9279e4cb24aac271296e2552728c27100c6591c20195db23f206ec0e48151029a010c3334e4d8c5a16ac4db954f0f26392499991f90bb6355c72a814903d252fc00896f32e1253741c892150a3d3926062884716351e4e3c98041029d3916201840f0026006c01196f32595390613696fb0bb65c0271ad3e123f128fe51f84809c6715449ae40c188060af415c87d101824f726f6c4031bda0ae2718c47d09021544a814e2f87220c342da94dc9c571d1497794089bbf09c41438ddf0c861172712c1e1152538863ad81e916c1183630685ba88bb47fc40c845c9c3b1a5c28f4e1b848641920ffc1ff2be538562d484309c2315cc92f4e0fa5ea504a1f8c5e717d60b641f84e0b9e9211348984e078b8a17242e090d28e57172c37b872a9c07172c33486729b4f369c7714dff92a61134a684dfb90521a626faceef089a3f826f7c5a9011641bc3e84ded8b521f422bfd5410afd0a1e99b82872c5937ae39787210d8137a62ec970a9bcf0ffc0e98d27847e349a6f1c7330396140a6efd611050e376e9bc845708a63dfa6ecc6d90759374e2298f529b4f11346d3844d1f460a1c7f14dcf9eb211348aa4dcb889242c2389c71304cd28a62a48a28873318241cc4dc58dbe583a62acd910b410e661cc826897f3051409f81a097bf2fe45ef8c551771370e3a783f29b83099c43d4dbd912e11126dcc24704763caa6dbc023019536ce00895f114f136b653c822a9b4f0a14aff4da18e4e0e541b04d9b9f360a1c7864a418df229026cac91d03a53646393839506b925264a482d505ae26726c5c40305720aec0308d509b0b01841184b2d80362cb26bfd09d21020c9c7fd4d7b95862ab45659743158935de556938d158935ce3a685a085b729f416d892a9ad718b415488b508061d5490381d29aa311441184d2d86a6074a090d2510241349e36c85ba965b00446b5476bac9a2cb43b590cc932f247c4cb89c3267a2722156c9a3133a25cc4d0899b0a860ab262ac38d18a926164e48979138e26141c6898c8edf1dbca6846dda6c20eb436e85ba991b149ca814c11aa0615542404a418dfe074a1cbc397030e0fc251fd49508f926966428c8d0a9228fa49ac5dd0885247634a86910b75236615488b5080609841cb8f6d03a122fe30381d2851b493c7c7828d200d1fce0f087f2915f0c947e2476f819a3aa23a9d67712f11c4e1cb81d080c7018c308c27123e5148e696845508923d7222ec0b7003647fc221428b9e9a11348a242839dce) (q (ReplayFast.packedGroup 6 0x13fe8b2911f0b420cec2b7830f01d240e227ed209239e13f427f85e31f5130d622b844b1e9d30561208f1897f73d5c3738f5897eb351484844158eba105251ac0ed062128be7e6909105264532511ca2f17ea0ef461a4a21946a30541e78a2291fb23f47ea8323067643ea296c48108fa14b463b42139442084ca568c28946b0f0c1e08a3497db2fb45fd8bba947f234c51f4c9f866e5a1a5bfcc9f214522a62d692d511510bde5bf82f6945f287c5174c11982211f24c6c1c11f1506560ca818b03a114fe0b5853e832727241db898c830f064c0c381d0990b00a4076c0ed19092a86adb91f92c8d2a465488aa115913f8653e938d150d3f56839907e9f9f0c8c19d90da9f87516c3b54895912a0a8a7d7c3e5054d3eaeafd8311073a0a927ced6650caa253607880ed129a0c327cdc0630482501a719d3ed07ae519a45fc603117d365663b95850b413546b258bc8991b0b542ac4b8f86420cdc8434b578b4235421e8c25707dd0f161e883c517612a2616c83ee92ff25fc544892b05a629824bfc97f05960b945ab497f92fe0b344ac4a019d1e0c424f6c4011b29045608a93c685c728047ce82e313d92e3612d8f9a8b1b16b42d2858c95db1a549a94ae98dda05ecb744acf8b5a16942f749cd80722732516c161012528065008a2c946f11f4646848087670ecc51b44a99c66120219ec4a906792aae1698a6293b7276c16682e512dd276e4ed82cb171d27664f78ae515da1f8455544a989520b34172896c89532e3416589d8867b501457442dd89522b3c25482dd06793e8e8a882bc9f434f9c8e34a0193da0b245004f9d93da0b344ff4f9b845216ea7c7c5fd1aad3e2e0dc819e9363115c4d844d58b5e13525f5c75517d521ce02888729f07046ca3e4ead80c63ab20afc1e102bd01be121806e919b018ca4e4399873223321cbc29b072d2b7e2588ade93cb00f44f24d8f8b86363a795c74328493c36a1692ca9d3b16ac7d542ed80c60bb2174c06305d1315e0258e9c96cb2d9462b4ae796ca2b9a70dc65d1c353bbe14c91ca97df0764950411f823e4d62487c06317dd1b5e36b890e9dc70e442d382970b4a59441364451842a1142627c033189d103e1fe840e8d0b100c342406f806201ba76fc5c123b53b4e0fd91d086130cd419b903e82cb059418447c38ba6192c3e1460d8b561832761c29b08f932d63d08ec28b1b16d42c64b21996a2c82761cec315610b5616a942a9d9b16c45e34ec3926e0b3c536452f8a5e11f275ec75b2bcd25864b082cb05c22da2759c0132b553ac685790be9d131a0446d4c3398663a241e183c914213a9e19b8321211536be6d78ea69d5f19043218e0c9d4f2fb460a4287850e07dc1ac4e0f9c1e17c2751c7550c82007c0e94ea185463a3c1374e9daaae547274ccf5304864252747c2a307220a9a3e0c7c108413a265d683cf145530ce5218c3307822f52741d0250b41280e50192029cff466c2268f8a8caf195c2804e77852e49aa739cd110cda332a737c3df04dd38be84882431e990c263d6830907553486871823d1ea9321607881d098af1f3411e8cb897173d3411e90dc96cf2d9c5628b1d15592e26a63939924612d9611d87cc8d9b1b346424ae79c5e1f32553cd2104212a664f48acb07922ab20b4c02302d254d254bc45d14664e3455d8a8f153e2af41c68a7c8e6b04749e687330e69285e50b8a0a83af075cb3c96010cfe2a5a519ca9915ce2a1c572838d154d285e50b8a3289b30c2c26c830c96bf2e2c5af8b8916aa0e345b24bdf97be315a184c25f06120ea2735c5b50c120fc40e94e679d621402306d0250c19286e3d6920d0d6e4b8a50bca1b146a0e3450b4093812609ba0dfc50f037d398e5058ba707922eea5f9cdaf17e516de2db8bb29ca3578c2ec94d9087d2c868ad9153212e1124a034b09a51640940e949fba41a10c24f9cb0913e62bf2466c9fb119a2c82726ce411e2208f483447078e9e1c1a724cd3b1499391631696ac9c8308d412182411e452c7e1ba8d9b163d38be11a8d789c370e541864caf80c634ea652cca5195d38567c18243219137ee1ca87309bdf0a2c37491569bdb41b465a4dcb9eaa090c84b4db3847e47526d3c6691a5d366e1b88377179527ce1e489f293f70f0c1e089fa9adf523c9174cfb8a0e33ea6b2c6552049355e2e096af0c29355610a822d08a31f342284d3b964a2cdc2878b32972753346f84b6795962b142a489e88a7305ac29c4a9da80227aa1e3c39914120f1c50a4a318e7e4c1a4fac30f2b351cd639a970b0b75273601e8f8e89b7136c8fa49898c5a5aea4aad20717d525361ff81d088bb2a7422e49498a3658fa223c0470b35019e033811d088d229622a8d6e897b12f49d5452f88e214bc2404899805e52d2410c821251d1e4e7b6802901ca053234cc4531b9515de20085bb123a15bc59d453d8c12074a27ccee71e220a4c7ac428f851e3f52273c29105263f3226eca7f155a0d94548445d914a2f2c1bb8b9287e3175c34c43cd80364b121e5d70104d10efe22a95d087330efc1e583cd14610b6e677835c85af2f2c27c8bb285ab13745b3833120ad0ab6044954e851b1dac22b94d0850f24741ae428583ce567a0ffc91d26c503062eb85db020e16a4948406380c658a444c40858392186c15e40638c22018c138808507fa079c9a2875d13ea) (ReplayFast.packedGroup 6 0x42b609690a181124ef284fc0e90e61422e9098fd2919f1b9c4675073a2ae0cdcb3350218f8a1912731ce630c893c3e61a8f0f1ea9346e2248f00917322e40d14689873e346a306c6890c193ec631d8f27157658ca5f7c7550b562fac39848cb951629ec54388cb17de2782793c0631c9a427c9949283052e17049578fb1145e35bc8104769848e1da2790c0cd20e52bee123823b1e521124793476984763bdc79087691e5d23562248f72862b2bec46a8314a0eb17fc2424f2d9e5a0aac79d48cf919e4a927d8cee7047a3ec2839c931271a24f2463c931127a231c4a150219e6608f486a4fbbac8224c2787c44d22a5398e8fe95849c4311d48ac4de9acea5a4448d4a219442398a6ecc93112220f244a14db99c9a36c695789268a7b36c429e94dc981f00e4a574c0b80722cee2ff94ae9613302c6074abb959a2c22512d227084912ae2558a2494af0c8419c9020919f489c4674961806600fc788465792c22aea183ce21060d13766f485bb24ce195a242c5c32926082a1d5cf5b06763bf2183c273029e32bca4483ab0bb60c1c2f48485167608b4320933315a24282183c3ab0bb639540a881e1050a5224657814f0c7609cc13892c725024d44118862d26664d7c18385a70b96547490a9363276e1c7c39384dd211658b499b9073182a295c14d83ef1bea1b8c690d23f2931295e3828bf306dd13761d585db029e39540a881e1250208c49a8862d04e632bc9af9489258e0c1c2d3951d242a0a1452b974d238a0b846134307a666096c316935f04b20a142d584dd03fe0c1c2b780470e9e086a52bc3ab0bb61db42f84691842647147a680d5228d13fe3168fa089bb16ac5c69332875716ac34885e70bd20eac0a78485195e47e41429489254613fc9638e4109ba295c6dc801d01d2111499b841f2cce190419883171a4136e69638db9088a36f400881e1021936e626e85e90eaa16ac99b841f2cce19041988317193234867a7913c94af179c2f483ab1271294e529833106363c3a529cf4b062e3c7a49cca57158113fe34885e70eaa32bc8fc8285029e09cc13892c71c8224e48b18d21212e599c32090ad09fd24e60a792c71c821a442f385e9075632bc8fc828512722b0452997508d2336e40a792c71c8232bc8fc828504e637647dd845d244a4bc434880e9237228026ecc2851eaa1db42f88abb089a41d26dcc14f258e3904ba64d659bb20a6c1d44d219a423d548718051215d34866dc8d208fc32a1c54589e10fc229ea59dc5e90b56179c3aa8e3719de19149618b3b1aca1b02850c7550b5624ec36085a1140e428411650ad814a17a43aa85ab0c7619a485691d4a15f458c1dfd15b01aa0efa856c0a50d522b4445f910124463b7c8ac4abbae9624ca53acabb059e29d2855c241048e3c5a852c049256d428612d87e49e1b18b4786509f9eb208f4872508b98262ab453f8373159142164d38c45095630da839c1c715860dd41b895eb182533762e18cdd040d3f565728ab706e62a1a7ddd1c108b939ce2558bc69447501c84b4a1f943e288a6d9c01d20e509ce6d98273083256da6d9c273098a3af41394d1b8c121b8261fcfd522392db654a8ab106ca2a0a584cc3f15890db608e93cf2e1608c2139c36d268a09ccadb4ad183f23d3a52bcad514a71424568427386da32bc13993331f7512162d5875525fe1a34360951f0caa36ca1d5c5ab0eaa053c08e92650d162db447d81bd0ca62c24a2642738b560db42f4875504e6100417a92ff0d1a1b046b2884e84e7053c1d5836d195e121452b82730982018c52942739c6e09ca52bc5ab0eaa04749328b6d11f606f4273865323a9294e52c8a4b14ae249c528868314a5183639386870c190db62f9836d1a3632bc999964686db17cc0a78caf090a346c93b83ab06da47047398ac3239229745278a5713ba19fc841c8db149139ce1d5927b279e5bd40318a5914ba2944493850f098255f21b6c14f195e121468d927707560db408e8e730942420c52c8a5d149e2944aea8a4a9ce733bc28191cf23f209ca1b6cd1b029e49dc1d590831ce6296452e8a4f1496295c49384a103b60db2242c1f9008e022c6d88f6d090939ce1d5908314b2297452b89270a1655f268dc1e71a350db61b69516995f06ec9884b03950a2f2c2858a86875732bcabd814f24ee39042ed8e5502a207840dd81f7195e4d1495187550bd22c0c999822d25fe1a34360951f0caa2fac20d83ab15020fca581c7c5195e2c0c0a792771c82176c72a815103c217a43aa8b6503ee4d14427893b0b4239cc9614b03829e49dc7208b65182a32bc03187c50eaa07dc93b884f127623ec36085a1140e4b0c13189d5160536f62ec8dbc9827366c6098375174d420e22e8b40995f053c93b8caf18292c7e6cd8b1f15f939ce1f583f304c639ca83fd6f31c8118e60e985730c712fbe3118bee982b372c60a82471b9541f624e8f0b818e4d42720ce4d1c823c2a83dc5730b7541d62ec91528fcb176c3f25073803605bc53c506f8b9a4be2836cb3b258541960198070945f00cc01e8efc8bdb172c2f644e78c0a182413b428f89ce28bc147909a89cf28bc273942ea00f0cdc8a344ff814a24ec6f584fe9fab457c19290949f9b3c447ad832506763cfc6a08efc9f5329e49a84f8ba6a20074b274f4f8d621aa416c86692ae5351632886f52ae5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b4497838d12852a269988a88971f5b7406280c908812dfe74e9361056d2a2654495e30b4658925b3d40721992286450830c96cb08f411a8f1693df004495b49e393c627ba58fcb1f22fe417418f913c856f237c15b43bb87760ee4b444aab95124fa254dcaab15352c7e58f8339064e449a58fd0290642411257dd2810b3636dc0864ac78012313a054c0a9015e00a2550d3b7241208ca54ec91d144912665dd8ba717724cf450544978932125c063969c952f2ea49c68bc695134cc4af18e9d2d8a0ada521c1c30376067a1a6c34d069e0e8470681d0927f4db4a7b44b592662b1c25a8ac4895f12c4257893e8187030c9dc4a25ac6e0e0a366c6cd224928760c8818503a125369e8867b0cba4fba1d0c1d1074228d24a4ca3d0966247a46bc517088122aeb6a8c290762300a3b4ca9d15a906fe0df935a8b5b16b445546dd81e65aca1ddca4307762872367c0391f491b365c796688b5b3a9c868831d228110564a6830e837f06fc366431596fe327c862833920010bee58f82fa860f289430a422b845a114436a822a83ff168c2d685af2a3a07fa115c2150f9a08b41158dad08a2006c00e8c2a85ab29ec4f083b514f90a3e51d809d13850a2e31d89eb126e235c56a8adb270e2a92049c28f01260a1414582f516d90a3e04983070d6a17a4145875505ea39045b2828f0c824a0c5538768851f024c183828505161d5432291fd242e252457d8656851736c49638db1051e0a2c15382a305aa042408583dd03363c34a0742d59c82024c14583070a3614741478285054e0ebc6d886ad0a0e1d54940888f062a191416a84a119f23c8465c43158516024c183851d051e0a1415385e90c5618b43208fb10cad0b562f485e70b562fac544428f81260c1c356851d0a0e179c71d85e905160bd42d58e7b15424e4414282d517d61f4416c928b07da0a3c4ea831485ab19045a08db88517429420a80b50126105418386b50d5a17a42f382850eaa16ac6d8804705160a6c8dc91d701ce03a436e8f6f07de1914906847917a50a2e04983070d6a17a42f3851d0a360a143aa85ab0d9e39348ff843f15760b541458dcf22ae57846f78337151510561398e7b16ce078454b81090216065c0968929082a237cb234a9796ce16ac54b4b679cf609cc550813921592a66b2d962317952a5e05592ce918f0a1422e42d595322d9a0ebd22508b9024e04992d90126231c0eb80b505aa4b1c15142d5860e0b54049851f29b2141c4638285094235dc1d783dd07d20a5c7208a969aef231c04981d71a4302d44f4d2c7054d2776066834686e7033405141d79c4a024a08fc11f06660c6c811411fa0920c648964093918e09c416a82850c82190c250863b060e5c24b9d850706e60ebc6d892c71c82047c37183df2a3a4bc422e8e891a5e024c20189dd03ae373caf08d210505075e6bb89e9155a075c5644093850a024c7138cb9089a195a049c307050a024c4eec3af060e141c250863b0536131423a8d771fc2373caf08fcd21fa30ea049c2a304de024c0478248823f36c4963837305aa5cec4638285264a0fbc744811f04ae4a4208fce4113ba4bc408f91b91d1d3a262608e2a93bb117456091572cb6599a1b9c2d5060e141c46382850c82190c2508db1258e0a9c02391d7098a11e42608e2b06e64e6cb414373a58e0a9cb8482a129363904b9d8e0306e6095ca8e8bf325e22a5a1b9ce410cae277422e8fd5244a19f41b94e2ba5024b1253ac0b31da50dceb3390c714ea0dcc7158665157936c658d91f917170a1465a49dd851641ccaf048c7850a2774463810902164372463c9dd10ba513c58d8d49118e053a261c4c3087d2b3601e80331dfd27768f989dc8d9f1b3c38249dd850a39041838507159a4894031867d149e297484189dc959b018c5278a5d13ba29247448a4a95430a1458d8aa09283225c0e880df018600a246dc89703a2023c01448c7a5b2147a081c10301a2035477442d585aa0a1486a845c85ab0b5446391f321aa4abc2e682850c760c1c28392b7258e004c00a885d1636513c8fc88db03c206849e58541075e3c9c96c8fba91b70c1c28392af050a236c4988941122224b4744892a91b74fac67792af050a18ec7938b8b1bd2118c97196652c05075e9b981d6918f429416a4789848e08ec79243ad923a489216ace41050a435422e82d51b620c1c28383ad255e12041538931125a2504495819b11b50eb6720828521aa11746d883070a0e02d41d692910f124e9c12b829b118e2fcc54b80d51e990eb66d880b51c820a1486a845d05aa0c1c09c85072cce5cec32b867b075a50549fe8acd0baa38ec61f43ad850a599c05a80b327d64c948de829b07de0ffc1d681c30b3536c614290d508ba390485d8b411b6142ee16a82852176011c08490dd9e1a591a16ac28521aa1174720814f1636141c8fc96472cce0b54957847d05460a9c498892d1282519c1ee88db8d02236c48842d5850a2c6c8fc90d52c8e3904b33814f0a0e11742d580ad016602d47b6814903d25cec32b8acd1a5e0b52566cacd23fe1d3c46384b12ea143566779224a19f005418850c9abde185a863c94312622c544a04c33986612c46f445639eda4b3a255c5630955231604788c4a17742cc8dc42058c2e48f410250b3802a5722857c44908aa3c52389d6570e2502ae05880ab1ed9) (ReplayFast.packedGroup 6 0xba697c96090b7a564c89e416394fa0ba40b1863b0be50de620383788e9701dc27882f70e962e566af8f4a8e9701dc3a5908e89e3450c8968077211e13c47a5813b265a448c8de891304823752278cb9500ee423c01f85c300c6090c10387b30f5e17cc3fe88630c7648c42789134972b44b403b908f183a3d2c1218b95227a1afc89191bd082637562038a7c983b4bfc9964b9580c601dc636908e81fb0ed407e44f180ee423c01884752272115494740e1906206d407084f086e7450c0668077211e090c0318031183a1ecc3bc87851ba901de03b91f304e20a7414b91431f9643ec9978f4b005a0334a35877d23c61194acb90db055227ba03bc077214a3f2a03bc077265e3d2a03bd12d06e6448c8a180cd048e17042e687a5172a01da4f7c9ef26a12e5622685ef0bb244ca1b9d32f1e960dcc2268457226642bc89e4373a58e4cbc7a5914306e644b49948fcb23e65bdc13890fb010203345ca4373a14a40b49978f4b22863f2c14a81750b8249d43ff878706e542be2e685d929ad42b62e08455060d42ae0cb813702564282854c38327ee4a146f8509d8e3e1d7451250919b5e2c4a841c5730be129e653c96f29ccf172c35a907b26490f1e2129275078d06a69d686770352194c7334a5794ae446481f4251a9b24fa412846d18da24d92464c71f11912db6368826e86cf0d9c5b64fb187d23ec23eac3e9210602d43ea93271f6141ee37d86f50cd241ea841c0b5299541ce200813f1aaa024a7e3c05104723f1a6dccdb9034d41ae0208666a09727342145029ad6a10a2811c0c30491394672893f6806f00dca2c8fcc882b010c0a6434d869a1052803c5a70b465532268c0452d85000e324800d000613442144b2ba4a2505c9ed4b17a7925bd245ecaed08aa112445e882a9297018c4a58a5105ca0b84595972f162d2b9635f92f48e871d0c3a495b28e872b8c3a18ae4a007115c7784639917e18e24e6c03f13993fbe2af83ea9fb7018ca03457f8afe4df272cc44b1f3509e61f282788e0b1d3c384870508f24faa3d2c3af06c6101cb9789308e2717643d246bd8d7a190c2f945539cb204ac09b85530e252d9eb828b669fab074c1a7881c9f9b00dc1034fc780625182072c12d021604240f081f91f8e006c047815f01c9186637686189f8f09b413588df0fbd3eee5c782ea8c9f1ad43274fb18abe069a256cc37095a269a7d1c7b7044536be00a801d00f1309e02c80ca95bf309c17089bf134e14344e34a1f943e36bc56f8a449a5b4f2431b8d2c97731c7ca514bb78c1209aa5d3c4571ed1282e5dc8a0b174e52345db4e7788f21c223b2c0db0ec91a262b7868903a51d960298764970339dc1f94b65a94e31dc381420183060802576cb6517010d661ac8aed26c53e1eab986f504ed2e562e08c4e8bbb177422244e588ae13921b8c05124f90d9e5ca837106ce2f627b7cf8d089a46725f2c82b17ca3dbc22a8a529edf455c192844922352f96b3f8c3e81cb04b40fc80e504922f941334f478d6a17ca7a1d4d905ea147a585c37106ce2c2a78ad2670a0939cea6780fe9b8b3e3419c8f069973113482543998b7e52a2079c39901e527ce447841e8a673e0478b83251e891396b81933719720c942259196878b41e4155906a81e70f144f9409581e6025429984e499733c547a183251ee52aa61f98e8f07dd25ce03186f291b72aa453282d3125d05b61ff816d11b637124acc97312b1326605984fe9453494c1a796f8902f28a440b4bbd9f0a08f487943c780723b82090d3cf02410f161e283c696731f14163840303a52cde7d28feb06763e52589ccb919312c365de8e7312f12c069998d8505711a565868b3716722c041c68b12820f1a540834b2996522f2a793cf871e8e0c9478c4f219fde3f1c1928fa698cb15942b4856b18c93a668558e9883ff4d4c0ff943296bf2f2c5af850b16a53b4e35b931c9d6319b4903810682cb008c0b2826e975b2eb4170897c9d4f06bc4b34b2992fa142c4bd49739652599a4acc92b12e60b244ac4ea3819a3e521adcf67019a3f6a13ac2af04e908a6114835a9d1342a48948317229539ae184951d237925562f48954905742bc41549d593aa0c22726c6b51a5d359636c8d649bf716ac7d1471d8e3a37ea26dc16709b5389e1ed93d297eb18145fa4535812a14d2681c1fb1a05201e0fb8806915b1d6445647c18b8a1f02553d445154d38963028e6a9c1b071475149558eaa2552395c6fd0e5524a602389288c9f172c32746998d323ac26fdc7291bf537be184867b2379345e04094412562094a67bc7c519ed2fd61599656974b4f9c113872f14050c261848ba517ea345c7fe4bf5865a0cac804430997ea0c2484e83391ff5326e64d9747065a0cc48514dcfa5d6390264dd747200e4252617d69f212109360ee824c974b0cbc19483312091047e08f8c2e93231d0c31f492581da0c2a3d3cc9b174a1e9c8014919ab1224644c883b51249326e8228c9b214d30ce1589350944330cc510449789364fa424b4db9abf606826dbc9c5094a26ca417c1e9105d36c61888a249543578c24d8aa08d1f1a3c9564a9d953a0e0a6d6c0151aef52f42d794c099f3063c0c1805a99730ffc18542b784b20ada64fd2bd214530ae39c819e972f5c0c226912e95132a241194aeb8d022e5a4edc9db14ee2bac16989429807)) (q (ReplayFast.packedGroup 6 0x4022300ceb30ba6015c03185ab046a00fc4f887d30f560aa415587b7203e1804305826f068225543ec903f028e417422594068fb30d8c4634317862e00823e3c5af0b562474a09857106211eee1098522879b0f34587474b83920d746c2470fa6a2024a368c7bb1f111a3e0f9947a8cf71ef408e850108861cbc7604631970a320a296c6310da113c654d892c89c34a4457d43e9808e4ada1f0c7550d8106a676481a8870f03ac6da42bf870e2d22052c0a504c7100c1fe94768433342c09d8ae6814b39ec05292c70276342c10c40a58e6e0afc05282630f9a0854023809319965b0c6f1973915864adc57342bf8f9a085409e8265827e024a10cc27101324af410c4263a64e098c13286b72912099435b8263008e5b0c6f180a515ce24e439281bd2c36080a132c263014a1c940de804704ca0afcb618de315ce2b0c5b085f2857f5224132c40123861f3410a873307fa2892131c72d0e4a100c09e86b520e617ca130cbb107d22822093d6f90426155c0d341218096547c2e7955109e217d208bc0392a5102c602c812881230484270408783c20ffc0b08091010e02c40a587df029a016c1c086af022e07840b083ff0cce010498a95b6822f16ac5f5862b0c5a3acc06540b18122021c2d582610162053c35781170f8a2faa08bc08704c20244058814f070256da058c091010e098408b81c909e20784093812f265a24ec6f5852d07b20f8413182bf13ea1a1c05842638122021c278812f0a5a0f646f581e1024e4cb413081c90b560994009867b12aa098cb23467b959e0af413542658122021c278812f0a5a09841ec8deb039207842d58f6d11b209944aa82c68a5b04bc2d580ab15b913c604381e101221adc0a68261024e07242e583ff0b563e745f0955d0f8a3d3a130c1e10b560f7498a92e5015e3db212ec5ab0155021e043812b0fbe0974085810911be0ffc95b826107ba4eec1ff808702561f7c085810911be097413081e127b109860478bf5176e10c212ec08706fe042c084812b0fbe237c1c0867b07ba591a043c3ff02c20974094826103c20244084810b09e2021c661847e84bb097404891c10cf60f74139425d83c20ffc0b080910212042c27882610116023c12e87f304e513c62d584bb23a509860858109012205841ff81e10b56066c296867b0e1e0ea492891c3061e1a3c6f582610e96030c2b68dbd023213c424f42618332066c085810902c20ffc0f085ab11be098461591d28e97066c33d8199021605841ff81e10b561d2c2b68c2b1eda0974139474b995e023c613470f87fe1ca449d86d91f0d19ee0b0894d074914b60858109012205840f082f523822c1446f87be81cb2e3c9e340b18b561f1433d409183c216ac07280b10ada02ac45893150d5a0244296867b97d60b1a296c5ab016207842b680e501564c543e240918a36024407283ff02c202c42d581e10ada02ac98a8dbd278e14b4131826111a514b63e282ba8163039433d852d016203243878759058d1c3e072867b0a5a02c4064874b058d14b605885ab0c56205a058c0e50cf602442d580b10eaa1f1465b89548163078407281610162068c1ec867b2b6d02c60488557016206741ff881b08fa14b4ac287d0816307840728161033e02c41ff86bf0cce2c6a33dc3dd18a50396048816107fe16ac084810b0492030c0728557033219ec048810b02c20ffc124810911be1f1c0f092fd129a3ea417a467baa0611f2072c091021605841ff82490212237c2d580c30f8e04b40f092bf27b20b04387806105ea253433d85b501c91f1e0cb819b090102460b083ff0b561f643e387d9098207840b088b907b202441ee82c681231f6428e80910a363eea3ecc51d02c20ffc26387d9027a04fc084810b0492024c2ed90b48fb31474263816107fe07843ec856d1a262c143e7811910bb5bcc04947d98fb21474263885d1d66309a42ec5ab0c5a205e3568bea8fb31afc58d409182c20ffc0f085ab08ea11cc5fc81a1027a0424085824911be030c04880cb098e018404947c78212042c811474b870245c230dcf5b064a3cfa2e3c5c50cd50d362b7834c89e307eca3480971909132640b95a885b31824afe82d925161a2414344458b9a4cbc104440f8e3e0d3c58943a7a7460e9a1bcc099054d0dce0dd81c908290ba60dd81c902990b564d789a90a1626aa119cebd037d08262f992f50125061e2e38031066209141044163aa7a1ffc3da890e80ef170c03184c9121d008603b908f0042436c11a806580c64af2010c0211f9601941b98f4a81fb014c226971680cb00847e5806300ee423c2e480651f9a1ecc3fe92ab228501969968913183a01dc84782412246051c89e8e5315bd00865ca802100ee423c1218fda8043008470f844d226601a4af180fd0c3601949f491cf0b16177c15d8187136e16a414d840f086234b46e185f281fb113489980690bb61114af1802100c6387c891921504662a2406486370b52022c14d80fd2a9e40b207ed21500d603dc0a7885d023a1f440e881e712a100863a58d5f1e961134899806900ee13c417b902d211e018c12194290f5e1f1c8968a4927d2473c2c585df00420aa49af80af02c6101416a402180ee423c1218063149250a43d787c70f621f643d987fd253e00ec89693512de60aa41a083792246058c174862d09fe008406c80fd14f5) (q (ReplayFast.packedGroup 6 0x34e03189f70c760364011801d21665bcc6ad88fd00ce015c010804912a60c8c05c876e80af07c40338021009203ec1918ea920e2434c04d80571cc1019e031908d0b7e17fc309885f10d2478c3e480d300ce0c9c1928ff481a7119446682351d51019e8338fcf2015015600796c100c6253a007d3a5268a1d748e683fd00aa190470180d30b9a083c55383d700ce003c4c24067acb6008454a82f11549003e8e680550c824e9406996f70fca17341078271042200ac008875d154e4a0c9979329268a0ff4701863b00ce1c4c007806d2e0a033411e8fb8801f05a40b6802100923cbc79e8f731f1a07cc06d84650102015c007416d8b8a05b47838f011df63be477b82cb0f8505b61938f3118163d220b4cee11dca0c9c7794067a39a015432093a501a65bdc3f285cd041e09c4108802b265e4ca431d8067059605b411e816882db3eb47d98edf1f6d019e06693a501a61d748e680550c8217345539283268a0ff4701932f2dee083c13882110056019c31d85f10bb205b47058f07064e3e320b6cc0f29be17fc79b41699de2537c77540d38eba4e948e6828501a605a40cb816c82d31d748ff805507fa0a148e6864101a63504095813f02764d1470193a503ce4a04b7992c5055a05a427297051d0a019a156c2ad0536011c270428d94a229649768a5c82db04ac9a281e707fa502c5ed82010216042434a88df1b8105a68e48a4d2cb6465c5b340d387fa1d7402a8641274a473414281e701a6207470d8b13069a15bc1c88169003a362c8ff80ca81a74d149d291cd00c6019c02a864102da4d141fe875d1c0602e4a6891cd0bb20a141b193a5051a018c25082d50a32034c036894f07ae2612069c937152a2b5456c80d32c290b56261851e82db4d141fe875d00aa1904701816d1bfe32fc7e1416da68a018c9d291cd00cf2c946258c4917ba0f5c1c68bf680ab4d143ae91cd050a47f402a932f197e04ecadf8ebd2e7636bc992830f1f8642148134055a39a1d743228e450c5247f49a293a5050a079c1fe973b0be24c942e6806702da107c02a813f07ae0c34227416dac7e037c247839302da2aec8138533027e115c658416d95da114c22a95811499019e9a2875d0c8a18a42f885cd2e764c948e68e450c4e18748fe9217274a079c1fe82d52c7e4b1403380df091e004400e839302da4214576416d885616ac55f893315922b2c3008abb158a02f439e8bdb07ae05b42bf89f906890b568e6875d268a4e9416a860107ae408216ad1cd0eba19147228cef242e4d149d282850b7a04fc75e8a4d279a0b541658b7d17062dea2dec75d0c8a391457685bd0eba01541eb830d29a2254c06a805324f918065488a7e8a2713d45c744af8662056a20bc063082d00ee018803b1e050f2695e9094878f0a9c73782a285ff12bc25a412fa79217949e34049809204bc78482ff0a26402411e87d285ff04bc784806305fe418c2e083c91f3203341e343c9825e3c2428990090b9a018c17f860120c6170421287f910c649b41e49271053a415c80f90490bfe186423c90608a27018c5ae82ff85fe417422b85128c0300cc28943c9825e3c24831820d0c7a180217fc04905fe40241e487d3a0de40521e4c12f1e121f4c11e83c88fa70bfc804812f1e121734024844d290a413a3d2d3c925890f2617f900920c604bc78485cd00a20f242e09483019a49bc7cc43c987920bfc804812f1e12173480a901f055608f402496a90bde0ae42ec87d314d10f2617f9009009241ba17fc12f1e12012403192bd048a17cc35f903e85db0a4c95e4049825e3c240248f9920c6205c83082ed20123a5459f905308e6415a176c63b20c6018c0248f99025e3c2401680cd0fee407c2e082ed124e0a5c82487a5207e0bfc1e3cac729050bfe22b844d20ba42bc82742ed8b9a18ec831806300923e640978f09005a03343fb901f047a091c80a903f0bb65bdc82482ed08ae4bd435f905c85db01247cc90630b8204bc78480cd005a018c31d83c7060e313c3fa87ff0ff2167400687cb0f0e1f2443180a30c2e0f3c1de83c905fe0bb401082a9069608b240bc63b20c6018c0248f99025e3c2401680cd0fee407c574904905f25bdc80447f78b8235ba17cc06304864af2024c7f720121734831881720a617f40248063025e3c2431d80330b8248c48ec926f10be0c1c14e901f23c64794226904928c6413c17c84832bc6405240bc7f720120124831812f1e1218ec2e691d90c0211d482b47f7825e3c24121806319b200c410387af10c6418c31d8b3f2462415c23a90528fa7113482746018b8209c43008033060e17fc80f8299167e4022300c4550a2704bc78443978fa210c41394141965a01e2097c7d300c604bc30090570172413c9e384490f7e2bd4a03412f8b9200fc30090572b7e413c224812f20a610943fc886300c64dec831412f8c02415cadf904f089207f40318fdb048208d481f9015028204bc28987bf265a244c3fb969f05ee00fc2e49057084a1fe44318fdb046a405403190630c7a3afc1838617203e17dc37182af160a0e5c29746018c021fce2f987dfa68a009a3ecc47305d5180603180b9209e18049969715239a40243ec903f028e0dfc82e93cf08962b7ca0347d980c6090495e4601a0c618ec80a860120a601dc3e946018c82418c05c904f202a170430087d3a65e) (ReplayFast.packedGroup 6 0x4d4415480a08aff173499791f30d6e15141f2870107063e2422b83f88a8b1adc2e68a268a77190c3208e02891f42942e6853b0a8a00847e4848f0d6e05dc89f8701144d1516963932f1b8e4adc0158015002247cc85285cd1aee07cc0bc96f702d215142bc8ff306e23e322bcd4ff07be479a1b8d0f7222e0144066823d06e201c42c98fa30ee105e60bc85530abb46140ba8ff28aa707cc32a91e72cca53fc37d86f503a62a04708453b89864adc00a8011214a4cbc29d83af02ea123c77890032b2a35dc3ff8fb70ef6014411e92f28a77130c8f98271256e005400890a5265e1574b7b855309c205dc29d8ef08abb123c7b48fdd174e17146bb90e7019a0dc22a9c4c323e609c4852932f2dee138429d85531f1113867a48fc921f2033404084e08aa75bdc26192c7265e371c8f98271256e005400890a502d235dc0f9853b1de23cec796854514721f043fa8f7f23c622342398f788a8b58b46ed86bd2b4e074a29dd2b7002200546bb96f723e609c4852932f0aa603342a280810a75154e8018fb72b2a014411e8c788a771384801853b1f6d151686c84570a7717141b844e188ae171462744c3a58e4cbc6e392b7002a004485285cd1f0a3fb40ba817722fa46cc06684c3227605a46bb90f3177a014427091b50b8a520cb1692c50bb22f5a270c70123cd130e8528fed02ea45f49978f850b9a03340bb91b302e24b1c1b182ef28a246d438086b70ce63b4c32884c3001e4aa45c044c393021a9c5e544a98bde17cc2ec86bf2c59088e02985d3047a088a0bcc4a902f205d47f844a99fba05dc8c0448fa25605d47e4444f8c964c8a01dc5ff0075103e240847f0982540a1fcd73b25ea383c32b81c91bf50fde11e95d083274b84170819316390fc66068ac105c2269a1d0cb77157a0b2c4d14393804e3c3465a434d8dd216fc2a24349860e16741cc4345868a115465c43459a363c0a183c5bf0cd64c3c955403b8c7a42b2017c03b200200bc78b42d58e1a482a156c5db1d390a36031962b14a109d639484770a765612134c0a51251000e2e2800284cf0294855424d8b8248c2069c72d01a508ae052855c8443029411041f38e5e103a0efc3db2e5905b6030827482d31cb438e413383be0932088c4a9147d043e2e58f4e81f73e2c96140f98b820c1a078c0f11f55035e0fc88ac81a719741d040bd814a428205bc5cb15a1029e0fc8b8c8137501c7cf40578cda5baa02ac75d274a4734142800f00ae019c852829b01f6026c05391ff00aa19146778629258655dc5418b0d15d901563ae91ff00ae1a8414291cd268a003c02a93a507ae019c04d80a7053603ec1388bcb06c6128405b80d30c762a0c07c810e814f13142c8409ba39a4e943ae8285268a003c02a805707ae1a84033829b01f6026413883af06c6026c05e8569014e1874b9c40bd950a25ec1658b5281372f2c31d809b017a187432284a101ae2e844bd8a0f179e23bc9c340d79796035c519897d021f0b2c5aa40d7aa2e07640ee8916817b2f2c57580d70ad202f207dc62d01822c0206bcba1141e2f3c1fb86c702ae1c6a05ecbcb0e7a02f453d8b9117462d242858348817b2f2c39e8aeb27aa21e43528b0316520b2c5af40a7a39a003c9a28bcb15d6015c9d283d700aa0a141b1875d278652c405b80a717861cf428686a510f24f5453d8b9106922d22053cb9b13022f442bc8bc0813728545ea8a8b173626045e881d50e8a142ca8b83490942485c5ac40678136019c32097388137019c25080570d424e941eb827100aa003c9a291cd0c76026c5dd897511d22e7450b938717bd026e02b86a1274a0f5c1388055268a003c5e5863b01362a1c28788ca813747341428363001e4d145e580570d421d748ff80d300ce12849d283d704e201541d7863b01f22f545cc88f1177e28445d1873d0d8e0b5c0ab81d5017a15ac34083f900da029c44188790f1606d43ed87a901ae044408782cb071e188401c809b0c6903e6483850f1d6a2e6c5c88a0511ce188a069c91712e225dcb2c897c816f29fc5a682cb12e9019e3ae86450c52485c9d28057268a17c42e682a31c6611f202bc063268a003c5e591cd15f2251c5248aff120e2c1c9e18aee80ab4d140078bcb239a5b040318a49128e2be457f890703d62c1a007c0570c824e9400783db239a01549e8828507fa5b04855812b027e04ec8f9934503ce5c2406996fb04ce02dc43d8d6d00ce21ec0f58d3a81a7154c3f240b7a68a5cec02b864109424e9400783db239a01549e8828507fa5b04855812b027e04ec8f9929306c61d740f3822b04ce21ec4fb80b70cfa0fc43de80d3284638aa069ce49051902deb60934507fa074c52085010dee5b8437980679e4e3c8452695ac80af003cb60875d204101569d2800f268a1d741fe80550dee172c8414055850a4e9400796c107b64d143ae91cd03ce0ff4810864100aa356c4628085023a38941344055801e4a4cb608285274a47cc3ae83db239a0ff40f390210c82207403189f700aa1b8c9a284050c761f9447e929100ae11e4a7e80b725d247fc0f58089258a04cc67d876a80af019c024802101f20c8c02b8ea912a6033405c94d0816f0ff420291cd0eba4d1400786e32d824a4c9d283db050a47cc81080550c822074069806308f253f405b92e923fe07aca5395bb258a33ec0b787cf0ed5)))) (q (q (ReplayFast.packedGroup 6 0x4cbc03890a51de2019c8f992c71ed2027c7c68dc500e602844f0891701a20b2c17082e51efe27f45048a130c82190c5b940a194860284b06897f271e502a050c6a123f22562039c07300ce4adc0158011265e5bcca6a8341089e3d2204fd0a523e60a94038932f1ed23bc466a807300ce09c495b802b002a4b1c2e686b7013e02847a480db063e04143c887e3014e03f44c6858481fb03f44f040a78d6e42948f982a5256e004c2e692eb014e03fa07eccd5122e03441708f7f07aa1b8c29d40a18aa653fc8f381a70141027e04f8f688143095c1cf81df0e0e0b8a04fc6b70bea2d8c7a487d5063e2832038d2b7002a47cc2e680710d7e027ca2281f30142154ca7f91e70af24b5c2b885f281434adc00880710142027c00a8d772dee1802050c071215e4adc0088015013e35dc87590a5014246147ee85c521ce45bc066823d2ba5028685291f3256e004400a809f1aee01c4857807300ce09c4015932f0142483c19c87ff0f2e0402050d0eb1fe63dbc87b80cd047a53c4051409f80e21afc2e692f500e21afc2e681f50be65c242bf407180e6019c8f98271256e00ac963809f014203f409381f1044a03340384225a1e62c7c066823d125507c604f80a101fa049c039806723e609c495b802b214a4cbcb7b81f1044a036c1fc885321e6444c3c680511c310896270913a83e346d422b8370824f47cc2e681f50d6e049c2a283e52e122a72093c6b70b9a07d409393ad1539049e35b92c7265e371c8f992b70026429415280ff014e427498540ff8cea4b5c9cd8a25252e09e44538b6c81fb0284963932f1b8e01cc03391f3256e00ac00a90a50b9a03f40f98271019a01c48da855329fe479c2bc931725ae36340ef857105c503f695b801503e6028404f92c7265e371c039806723e609c401580110b9a1714066807121e62ef40288873290646a4b1684a90bb2569c5f785f08143027c997807300ce4adc0158015214a3fb48018fb7047a014497989b10ee21ddc2c985c50f6e48147f9822501fe0d0406d96651f91027e0398067256e004485292c7265e176cb7994d526a20d040508fed20063f244f280db0bc23fcc2cb925f0f2a18b418f8fdd2dee4d5415d407188ae03f40388009001639cc04f40fd8eee1dd4902878110c203fa050c5cd23e64adc015806700e6033413880a30f0e1ffc907842308ae4bd435b91b480e7019c8f98271256e00ac85292c7265e3c1c7cb80cd01461e1c3ff807320b6115c2114073a58e17340398ae5202501ce99792c71e0e01448528f9700ce47cc13892b70056033411e80a300e61dfc857877301fa4132033d0a5258e4cbc0338f071f2e033405040a78b9a07d435b84c281434b1c03380a1265e3c1c95b802b014e404c028823d00e642bc35f904d089a4f8ca4183410b8a0e0c0249383114501ce82d8457283201ca053c5cd258e4adc0088067265e3c1c8528f970142411c0f8901d23e63584b7994d526a20d0481580a70c8e049c82690af20b6115c96282ef20b2038c6b387f50f960c041dc82fc85df176c32d8bd6824f4b1c03381f1203a47cc2e692b700225bcc9a880a729aa0284815932f1e0e42947cb904702f6417c6b08271005610ac029844d05de049c82880831662313c3be85c50d1e01243299058824f4adc0088c3326a253542ed8013214a4b1c2e681f5161e540c21884730aaa049c5a192ea85df1f649e341f1a14a02848f9817984960a92050d0a5258e019c7cb932f1e0e47cc13892b700225bdc80e80cd02f207c482d84570141088e066823d0446550c07e41f1a58e4adc00896f7203a05e49978f07214a3e5c06691f304e242bc826844d014105e615482ab26a2404a033d1f304e24adc0158015002242942e6932f05de42bc35f848f00ce5bdc0bc929b0af24bd4852932f03e23bc47df8fb71fc608f4111844d28fe1ee20f8c1771f124664368911521ea44fc0f88081047a03343b241799f1a3fcc8ce8f6f222e033402985bd21ee08f4ad7822280cf429417786bf23e6173495b85f325ea5cecacc81791112019c152417985de1afcb8485cd25ea123c95b8015214a07d41c18a9d080205e2247c2ef0d7e173497a848f05de184c03386bf256e00548f985f32e764e7c67793eb0aba2f8c12b8db080cf1afc95b8015214a17340fa85f30d7a1904b9d939f2e12175c0338383144a27b41cf8f828c27123c1778601a14a47cc15286bf256e00542e681f50be65c24948855d02d215fe02a8a9c8abb173495b86bf0be65cecacc9709273e42bc99781f517c60e0c32b89ed0c861154a6d448f85de1afc85792b7002a0044852932f19aa3bc42bf8f7102ea05dc0b996f7091e3d246bb81690be64e7c948857317c6195c32184491efd123e99785cd1f125bdc8578f7119aa1afc28383270e463dfc2c085f30d7a4bd49cf92910c823cb42eb857316aa29043618a3116b10bbe247945105dd0fe619380db236e48143fd959485df429417783f90ab9130e98e8d4f2dbe41ea1fcd2b70d6e00ac261848f265e42942bf85cd25ea0fe22bfd3131ed10fe61fc8175019a439c5d3805115ed0fe606d8fdd20063edc18f8051047a1e3a177c48f05de130c99791f3214a17342bf8ff320061adc2a283e507f20e0a2bfd6f7091e0bbc261932f23e609c495b802b002205dc2bf8f8d222e115c06683710b7b) (ReplayFast.packedGroup 6 0xb8c3b482dd1d121f82171c4790406158210ec67505c600dc0fc808b00823db433a92d32aba087435a85cb2ae6043c0a68651036e16e46b585ee85ff11e48bd42fd816a0bba179d4e127f632042a48c7a85df022c33a821d29ba021c9df93e505c71ad40a7417f8a9207649c2926902fd07ae0f5841885b3008c9d6867709b611c2168c331009107ae0f595ec858f0724b3d42c1896a0bfc49e84b315c5018617a92ff06fe0b04030951f0d6a1ac4168814e80c30b1c030827f2b6e00dc97f82f505821aec168837f0d1a16ac2f482d92a3a47548128b1b01f61f4430482ba85b300dc3e2856e85a300dc6d783110e62262416142c780c209fc1bf868d07c256da160c06104fe1a342d587c517d656da15ac0432aa101869a2811b06fe01840438d9107e61f146b94061806e046c17a92ff06fe0fb41f5874d0abe078416881c300c20ad439482c70e6236bcb6842b5806e1d3434685ab0b42114415a870300ae18bc1608b1885a300dc3a68a3501a62512163c03718aa427a15fd485083d0ade123823b1ded0a7e01b8396851b1c9c69342638026098a13cc03703c23422131c023056d094e08d8018849f15243cc4225808e086a10cc0631b96288a06bc62d24c6035c45942158c5a594a079c0370ae5029e10980a701e5083601b81430ccd07ce4ac805512fd07c602a838283df0ce4374834883bf194c69441cf852a47820e5c339069907168038210837b0c74a90412786de112c22b8f5c80cb18ac9e3907c801f049c77f8065208e003cb8a8d5f1ffa3e4c14982a7017241042259045028e5634817830904822922007c1271dfe019402e9047108e5c547c98ffd05265a7c153828d1296003caf641638fea4aaa032d00f024e3bfc0328147208a02e48208163265e3ff20b1c44b02c5019680781bd205e08ec0328ffc82cb1eb42dd826f0db205920dec127265e3bfa093c7ad00d60be47fe8127089a115c22a9041208a410c2ec90af0b9a05e40dac0930bdd05e601b85cd215e176483785df276e162c97a91cf27d2190c27b933305b21f420acc09328ed049e03190470b8249d43ff877b0f0e049c7c980cd166200248324127a08e170493a87ff0ef600cc17c8ffd00c61fe4431812705e6403a093d047041a0a6480d8ebf0c7641ba08bc05107ed044e13e8ebe820b113490f410184ae2dfa05dc4a101764ea465a80550177128405d82a90226009c2c881010966129c08241018942009c2c880bb188e040425641138942044c4e094151392080c4e3873d03ca247c05d89a71b6e5b3c22d934b107621f40138591137e1d4ca124113938a55d46db84ac817702ec4e281170906129425640bb81762de41698c4681771284a0a81e50966129c4a48b8718be0fec05d957528ee12841018c890b22322c63e85470d8a01ec089889317920f3c95d411398ea1d7c63e815903aa07a40da81130b062fa208bc4a1282a26cc4e4957513821b1408b89bf0b2251da08bc4a1138a259430f83fb282a272410189c70e7a01ec33f885710fa269c4e284a10406271c3a98f2a820b2e1c62f8101971e5b6a053c257074a070c1d340a588f20a9201bc037020a39ec08080a7013202946cc40a78f9a08544f480a7054e173408b41019cf60a9404c80a51a1a040412740a7814e0de41274105837a05e409381050f9a0aac0538d611db638f20dec105006e39720bcc127020a092c01b87cd07fe06f40e2840307fa093c0318099033e0a7c4fb82ab15e22bcc1da8e5c824f39ec01b80a502f104161258037024e02940824127849600dc0de81c5024e0a8412780630132067c4fb87cd07fe100c1fe82ab08ca2bcc57891e3076a1eac4878d7c824f029c12580370f9a100420182ab024e026468681cb1a86388c700834306322d1a0e5c7cd05560ffc20181cb1a7e37f418f82be83971f34200840307fa101c76d8b5b068634e2093c037020b0a9473d40378f9a085401b81050b9a029c08bc2632686024a080c0a71bc204046f2410588060ff4a3b840307fe041412780990546519c01c80630f9a18ec0938e072096045c3fc823510c6368c9188d86824f10041fe943f0b961f3410a81cb0e5a1c940de840301263acc0a686b51845045e95e82d11b4504161278099020a11fc1ff83fd07da0ffc1fe8fee820b100c1fe82c70e6e1c9432283ff08e6517c1f541018f9a100420183fd0476040201bd2c7014a1cb41ff872508060ff408280370a821c0c4c583ec806f086403180a508060ff4093863b022e2d44151824b006e3474672966b19e1045e08294a1014a045a093c105014a528420183fd175e045e01b8cf519ca0c9469140378072041410c8063294202943e681ef07fe100c1fe8e07006e066c1f583ef05461b8ca3380651b5235d46d18d870c9617f4ad091df010648d49148867090610bc3c28d81166256fc65540378e5a0ffc39b87250e66100c1fe8bd30e0636740b883ed006e0a8ca338e90820b528410c80630f9a085439983fd257a35d408286b7144904163e6840108060ff46bc81018686298c54782cf125903fe3b1846481fb018cb1340a7839606f420083fd258e4cbc267838281430b4cacb409f8bfe03e2039c5db20d901c60e782a480cf4cbc85280711de2019c8f98271256e00ac00880732dee3cec0409441022e1df42ca91e304a60aa49a88f2c80e7)) (q (ReplayFast.packedGroup 6 0x1fec4218ca1106e1fd440080f5060e11cc1ccc5690aca367c763839919a2115c288439989a25c5473c84b91ba10c1e04a84731cf2367c30984b919a25c546e840f5807216fc21487fb1086328404685670aca3a4c07a8e8d0b0231ec2aa8c8681eb00e42df84290ffe1ed40f6808d1b1203d4183859d0c220e6207ac5cd064e0ccc19c932f1c1238b47258cc50cbe03d494291f3297a5bdc22b83d71d3a195a2dec4bf18b5166e14b8589a66218c225cc56b0ad258f2220c60f013a274a1d3c1010b8a00e41d38ecb011a3a5c1d184411cf90e8e08085690aca112ca7983a2888315ac755848919ae115c61b43a78202171425c8e7d0b363aec04a808d1d2d025627a84890882319404a8589074d166e080886f10061fec63544b9807204042e284b91d7652cc43744b98b36113466b81010b8a12e476a85810ace15940468c7b0a4e3a5a25cc1010ace159463587fb108612e42a6459b807204042e285670aca395c64e8e971d76166c76a8c6b0fea1fec40088430c26153466b84b982ee12e22cdc5670aca16042938c508a2f556421a43cd879a23d2273c7fb02ee3ada26cc8f511da0f362e2808c86bf159c2b296b718d50236300808c868f365c47f417994e22adc1658b7082033b742de83471b5605e447285bd06be3a6c08083cd1a4a033408b861c879b0d7c2cd8e9a86bf04042de83471b5635a48f287f5154605e62688cda820316f41a38dab09a2336c2e681f511ca15ac2e0803308ae3b4485781790126018c0808e9b0bfa35a48f2885f06be349423c8ed90c324ca4732435f80c62772080c5d90bd61ab435d95fd06be15ac2b284890e2610bc21f83cd002216ec27a851709ce1984597810109b1174e6b491dd049916f674085bd068e36ac2e6844d2686336a2dec3471b5616f466d861f10021fd42e98d250c4300e4947461f808a15ac2b48435009e01e22e9c5bd19b60d1c6d5856b0ad20fa402485d30fea200421a804f108d174e01e928e8b7b15ac2b48053086a20043fa8aa2868f16f41a38e81089a3b1430943478ba634942de85c311ca0d1c1f38e5704723a6c30eca191bb90d1e2e98d25052616f4018856b0c3a3a6ca618347102a01b4b95461d8b7a174c692829311ca28646ee82392579184e2b5856900a6113421a45d391ca184c3d591e51ad2174a309c5bd0062170c2f0c063292116f666d85bd1a4a170c472856b0bc211cc74d94c30c0347943fa94f68bc316f4692829311ca15a42b2847f1d563a042f08ed1286a112ca7945e1828e04f472180490bbb0cbc2ac45bd91ca16f42e9c4751d3516f6020856b0ace15a42fe845f101e1d9cb6188471d02013c02e843b0ba637722dcc80d1ad1166e23a88e481a71c9c069835c879f146495693cd03d21d5c39d83cf0405026e04d8591019a501c84995cb21351646a038f10876f22ac5d48b9f076e2f320cfca2d033d161699f85848b1707842d592e528a915fe2d588df04b215fa0c4c04103120bf22c1d46d054515fe7b681d08af32ea46148c1f18422fc461e8bd88ae70b0c34383e08adf1aa4ab985cb0d62194437881d2882b04740f08279082a49922aeccb514da01544b282e5170d093e4f58ad51562093c56d4553ad9a123e3a7848e864735fc2a98049064600822a9c325295514ee3a895cf2e6d00de01b853a8a8f00dc69940b1806e02c22a2c03719f114fe01b907a8a6300dc83544fb806e399a27bc03714f1139e01b863889c300dc32744dd806e3f5226dc0370bb9133e01b8d2c840300dc1004447806e111a261c0370d1112ee01b8924896b00dc50e44b3806e2bea256c03717dd12a601b909e894b00dc26e448f806e369a243c0371281118e01b8fa8889f00dc6d940b7806e02da218c03709cd03b601b80ec832b00dc0ca442f806e22fa211c03716ad100e01b89fa880300dc3c943ff806e29021fec0370e55092601b824887f300dc68943f7806e24d21eac0371a910f3e01b84fa877300dc68843b5806e201a06fc03701bd0e9e01b8896874b00dc4274397806e207a1bcc0370d550dc601b881c86df00dc298434d806e1fa21a4c0370fa10d0e01b87ce862700dc189431f806e1ce218ec0370e61022601b8088860300dc33442fd806e199a177c0370b350b8e01b8828825300dc09442b3806e15ba158c0370975016e01b805a84ef00dc2314275806e10c2115c03704ed074e01b81d283a300dc0e8421d8eb613142a8934e842f00dc3a786d30ae505962e68c7e817f05943aa91fd1c6e080c05f822b017e080c3aa91fd1c6e4fac13a8a67043a35545ad8aed042e4adc40c88b684eb02fc1658ab0843b0dfc10e422bab7e1efc45b82f5042e2a3c1658b5a842f085c5b48b6f16e21a0c5b54217842e0b2c5578ab70d062ab210bcc31156502fe10187550c8a18748fe8e371326257c4ce8995017e085cadf87bf116e0bd44cc84871305085e71b8755132624c49f5822b043a257c49886bf06fe35544c1821708ae43b2115ce370eaa257c49893eb043a0dfc6aa8983042e3ca210ece9903f34adc008870e82cb1d548fe8203021f043c69b8b08821f306c58440e7806e0ac4427408b8cea00dc17e821d008e55442e584e725fe022c177829b08220a6412581f92aba04349409573021e08c407580e702ca19446b28637056635ac0538275045604a429f81e91c82) (q (ReplayFast.packedGroup 6 0xe640be879b0f3e1f6c44986ef180e0e3c4eb824b013a2d142aa82a3014a1f7436b9590873308742ab8555037a15941dd8ba3037a08742ab85650aaa0eec1de8bd4843b06f40f5c5670aca15ac634802513a2130464a82e515c106f607a856b0ace15a40f481eb037a51346318ec90a32156c33a41bd81ea07a410e8653259a14640de85290ce9087604681eb0aa214dcb9887270a324ab20f5c4bf004906f634583ce811b00941cc84bf0732023407a856b0ace15a422183a7284e1cec4da8c630cea08740f581bd18cd110e0f29280874f1cecb65844287330e6464843a3abc64fda1ccc0f5073211a4a264399804a122409087bd08d20094244812101ea11ac64985670aca242407a81ed8b96499a0dec2e7183104862b385690aca31942348c8e811b11cc012c10101ea0094485848111e602341cc88ff03f6470c32a81210d1a06f40f6439988fa23cc07a802512161204080949f11d6099c40187fb255506f6358842f01df1ac4ab98d4501e619b2046c0f5011a23fc071c6551a5d023608088f3090203d494d88bb052a17042b5808d01b2038c47586530ec223b48ef81ed0dc61f72046c10111e6120407a802512164a6c45d82950b82023447c81bd0f5607b441180ef293e23aa077c5670ad237e2046c10111e6120407a929b11760a542b385690b9e19d433b86e30c8e194c47584d3104e218c30b863b2d09009608080390ace159447980251206139c952402581ea172c1cc88eb020223cc2e086530ad6159c04688ed0ec251d401280ef09ae11ac31992670b7613ec2ec850287330404b9188030ff64aac47941ed91da07b447c43078b96190c115823781e617c20f6c56b2986479442f88150f6a1e1c2e182932932333c1729230820308dc2b585690aca0404680844b079a14442c984df1065040611b85690aca040428888370ff654f467381ed258e3382080c23708ae328c08084d1007e339a133c64d01c64bea11bcd1501ea23d427086e31a3e23d407a85670ad2159411b86470ca6343c26588272a262104683854b08e6346211bce4d01e907b647a80f503da346411b84e10dc6347c12ac5670aca00f42e096b8846f345401e88f5046e0404680844b060d08de68a80f70ad215946518457188a20bc620410191ea3aac08041ed807a23d423981019a0e0d1c68f40f584aa03d40198517046e0fa41d181010b8a07b423a84290ffe1ed40c382671daa0d1c74942678202171421487fb10861fd48f285670aca13642a58e971c7e1bac2338e5f1bee0a6c133423784aa03d4019851703da04042b38565046e18041cc852b23ca208c25b886f08ea149c9078e97074e3b5475d87ff0ff6119c40487b5108637dc6eb854d02e23bbc6d2823919d1180607a80330202171490e44b7820239e426c8e7c874704046cf84d91b4908de0808d5d09b2358a07ac0f504aa07b411b8ed5096e35741f48d9f007e0e8a25bc2551daa07b401e83a3868e180211bc0f5020208dc01e84d919ae010425b8ecb07465b0c73e44b7820200f426c8d5f1bae010425b8e7d0972200480b44b783da16ac12a85670aca3aac3eb805f284214e4b92423781ea08dc30784b707d24cbc653460f820200fc26c8d6319ae04f476542378202183c6b18cd707d236946af813b1bae38fc11b84ae8c1f04042e281ed1942136441f8843007e47943fd8d690842112c3078ca707d232b2307c60f1b123aac6c1460f87d213446a340f5820209540f680f51a3e34646518ca10a2e20fc01f880123ca339c6b48d072e2a33b425c8eab1a01180623a8e9289b3171426c459b88ea3a32295c44d0c2648e451c45278202171421487fb108607b41a38ca11d723a4c73c80951d8d145e08085c501ea347c68c84d9a0523282220c033007a329a1e6c56b0ad215942258511106620dc40087fb0a2d0e9e7658d591d1a00f41a343998ad21594aca845729e50d1ea8a8d6884ab07b407a810108f211cc68f8d070bfa35a440991e510061fd442f920f19c2337c4378ce71a1e095467e806323c107b60f6810111e616fc07a88f5068e23e401f839908510d1e07a88f503da040447983471216483c1ccc7f523ca35a41afc47711d90d1e07a83e911e907b608088f301ea23d44818ca110861fec66f920f11f20fa448540f5820203d447981ed12061b9c1af41ed81ea040447981ed11d60d1c47080990ace15a42b284d90a4e5c9463843478b7e00e421487fb106e0d1c1cc88f8868f00e42df84290ffe1ed404c83cd11da07b44759233064a0d1a1ccc5690aca144422b844b120a1344471425581d656420f6c039278903d608083a70b7e00e49e28429011a1fec4218ca101ea3a1c2398eb881eb00e408083a70b7e10a43fa8801011a15a42b280f503da11cc6a5830704aa3a342c08c7309ea04f47348613198909562df808d04a90c1e2b58565188a12fc61b425588ae112c662961f1cd107b601c85bf08521fec4218ca10ffe1ed43fa91e31aba07b49198cc7064a396c70b92850a560e1412a8df283db4b1c6cf40f582020e9c01c85bf08521fec4218ca1106e1ffc3da87f5100202340f680f51d260c1c1cc40f582020e9c07a86e9007216fc21487ff0f6a07b4046856b0ace11cc6c48e4b088216f4b9444418aca15442ab8c911476130422089c30b362cca07ac0390b7e10a43ff87b503da) (ReplayFast.packedGroup 6 0x398c32a83110e020a2418686fd0dee07ec0ae83fd23f616820aec02308e236542d282d882430d5c2f18231003a0c4a070c5ab2049000600080e0823b00043d141198002216a080c00110b103d600087a881b31bf437b81d2818702d47d8408985f602240308b0b149e0d9452540a58faa4a4c20b409da65a0b1204ad36308b9023690685a081132bf452482fb06d6018457c407ba2ce42641929120805304ac09b8268804b1d2c15d80728017173410440058b960c042dd40018016001476580f50b9600042ec80250bde03d4358800b000a238431d86410b560c1c18091d50c0e018c2e98e8c804b0004005800511c2176407a85cb004a17ac31d80630ba6166a002c00102fa03d2000c0f5000200944718e7d00f6360ca8880051c8e351c014808c80f700040058e7501ea1ad42e5807b0d9239c203dc001001639d407a86b50b96337c3fa882304ce17d470240298dda0952005c0f500161adc01485d92671002e03d800b01ee141c0a7407b804a0104b618029800201ec7148029198200946af8dbb0476002c07b85070aca211c08c814d03d22b5203dc001005233040128d5f01ea010435b8daf0be6017e02a839280530004005803d0ad2159422b8511106e1fec21385c11cf9002e01280f50016194c02f92cd00f607a4014811d011100a601280470b5603ac221802880f70094075809500f606348dc4095804a16ac075804701863242046c4791cf101ee012807b038209a203dc0f50ca60b8c966405f80f6329c22b856b186e00046a3890b0912352c6b185b91545002e005805f00f7242c0008d4709a23aac6958d4b007e048202fc00b1aa611046538457011900362e596c6801701ec01280470a0e000407a800b08ae003447189050bb2017ca10867b0b560272006c095001a00fc0128475198a0d1c66b409d8b9606a4447400d8b5600940238221000200942b585670ad211d466f87f523ca208c266800d01b21184014805f1cd102560128047000203d47388cc9284208842e585ab0351002e03d85690aca002a046c5690aca023203dc02500f60fa447c407b8a0e15a42b280051b2601ec656803308ae023628885670ad220cc41b88230ff6132c2cb842680f700040028d83004a011c09d805f2b7e08842d5813509221002005d4f32a7900161f48024800300940058475000a0004402881100f6112c7658d691d1901ee40087f500f62014408856b0ace11b42ca845e80f73a5c2e08420800300940058475000a15ac2b385690c2612e403d844b086a10cc00480010b2610943fa91e508c233146af8dbe8017001447088f30b820f32002c0f51a6a002c002802501ea563475d8dc9097220144088d6908ea3a1a005c0f50b9602344828033089a002a046c08d100a204407a800511d6009435a813d28ae242c37188f304aa35a41af8902811b03d425c80948017184c40087f5084a170447940058ad6159c2b4808d0896027426684cb000a002a04ec56b0ad2209440187670ff610cc21a85932ab1023604687f51002208c30984b92e460272046c5670ad2023426684cb000a165c214408d904a1d9c30984b9011a027603d84b901ea0274ac6813d1a61027625c86131966563407a408d904a1d9c25c861301ea01ec046958d19650256ac68900811b00f44128767097200946af92a51bad01ee0128ccd1abe3732005c00b0b2e255c21a4025813a0094239807b011a55c4012856b097e131460b89b305ce317a046c1010ace15940ae80a5011a05dc2a6883f1086208c3fd9723255602740128e7d012a3aea046c08d01ea351c0bec5cb10590296080808d01ea05f46b192ab014a1fd20bec101007215ac2b385690aca05dc2a6883f108a210c40087970ff653dc2c9955b08750576080817d034e39e40ae88010fea06b20d3c02500f6161c04e80f50912017cad3923711ae0fdc180971f0da619c20bec08d1aba040407a8cd102fa367c0d381df1d725c8c40187fb035b4aac76a41a781ea33440be8d9f0b9e1ad4104417d811a35742e481a702fa38e412294d2834f24fc080417d81ea1ae42e592f5121e37420aec0f5097256346e840a5900212e4ac68d30813b11fc03d855100f600942b585670b7901ee0f58025020203d433187150ad606c43888565014a1504239855500f6163c04e8c5d190e05745ff84c102ea270c377888b0fb60e3c1258588813b02742b28a3a80f702742b28a3b01ea194c0528555004a11cc2a0809d020200e4331807b0e321c5438885651922321c26089c3051e320c17292bd02ba05d4377889110da05f41a3863e82fb03d472593b31b11057604681010072352c090c3471ac50296052802509823242052c02508fe11a4263409d8ace159404e855718f50276012809d0b56023407a89b908fe1224090846b014a07b428140a58ace009404e856508d227442608c9502421224246848b011a069c1d789b902e2040401c80f50cc601ec38c87170e2a06c4388850707aa05740b08c05014a325c34f887911021f6c436838f13220b4cad285ff1a2d029634586b306de141204ec09d0ace15942b58c69011a009423981aa813b159c2b2856b18d2155c23f408d813a03d43299573043a02342aa847e813b023423f821d011a163c0de85650aae28ec10e85550a8206f404680f7004a040407a86630e2a06c40d687110aca))))) (q (q (q (ReplayFast.packedGroup 6 0x7c25085e90bce1d5431685ab019e0d8c04284030d5e09d45f5928b01a22c043048267094a2e3c02a810103c202740af92c7018a0804153409d83ca07840428363029602740a082bd09c60edc2bc8541163a064c56a410187de084c153932f024e16da069c44f046103461bf80cf8bd21d5431685ab019e1a3404685a107c2194433c40cf8bd2179c31685ab160202dc49d8d6b04b60a34996814106e60af2041c51b2591002693092631871001e6168ebe800340f40048001206a001c23c8f90800f00e40048001206a001c31d806308e6537c819400781063bf400382f9053e3fec14b85cd20de4064a42900d044640c2041c0b9019e020c81c40cf819e47940b14083a062112c01dc1fb1ae1001e04c8009000240d43d6902f052a00ec7fd80071dfa020c06885f3159e0b0c13f896b017240c4069903908965a7c077830881a71f64ae040d180763fec81782952579033e0048001206a57042418473298640ca041d72f054e105a003c007007740bc14a87ad007217040048001206a11cc81980830bfa4cbc77e80cd1662313c5c4878708ae18ec4349039034e073c0244009a07a00247c8952f0076173481e80cf001211fc81d8001206a4d0c2e6806303ea0adc104906f0bb61d5431d864106d63a9402440cfa07a1704004847f1f22018c0678efd019a034456395d081a33bf401d85cd000240d422690310bb228640da40cfa65e00ee01d80071df900ee0318ffb0012000481a80b9206236bc14f82a3257a08d4806805d0f7e4cb42ed8e55186601e4157803b20720b1422583f0807738ec0a1818d0ab20c8c069822101e20d243219684801300248528ffa8013018c17c92bd00763bf2000c0012079001e17c8ffa800318f40008f91000e406481e80091dfa0a7c14c8ffb06fa4e7401dc2351abe4032004d03d000e40640008f91167e49c47fd400780123bf481e85c10bfe018c30a885f23c60df407c800705520aac3df900c8013018c019803b207900060008efd019e115401c8009206240f441081170906578c8064009a07a000477e8053019e11547274001807202642508d3d207a170403180d10fee40641be93ab01f212f441093b50fea1ffc3fc85990b3e17e42fd8483001201f4400878710c656fc51b80a30c2e40c481b81d90e7e10e4275810109da13a4000437d889202e4818429f882e4d142f98055082d0a363aa85e90bce0a7c580828d0c12099a1b7c64b007e297a15bc2b71dfa08f4806436b8d5210bc00242bf8b9a0afa1afc35f043a0eaa1afcf112b0e3bd21a3c2b9052e2dca186c45511a90bee2f2806907690bae8d686e9235d041e083847e85cf48341a442e3836e23da16cc179164624f2168c75126cd0b160f3811b2ac50a3e0318cd284ef4c942e5874f2a1107fe02187210e3e48949b1805d03fe09b607491c684d3291c1eb823f89e20cf44ed838d11b507ee9a280550be5037e10e90050666434206bc49f05d63c2a00fc01f0eaa16ac32080d701be4a448fc81c3037614c4049829f0d5e106c29e40df8bce357c14f872703f601846c240d7803e0154b23401f8eaa16ac05a85e70c82007c00280b70d521d5411f8277214a09a200fc01f0c8202b405980b5098a11d4260847901be1d5425080d71abe211c0a08c2700aa0bd413686c11c1a151a136d0a50b5617a450386af0c1a097c14d89d512b1035e85280d704da1a343578289a586024a136c7550b5617a42f38cff03a62fac9c58269854201541f740d7a14a1d542d585e90bce33fc06b8beb0d821b2c13482a116020df41f742698b56179c2f4875503a64a2c5f590a519fe092c14d84c305e616b43f08bb3178e2f0c2848e1481af17a42d58a0704b6183200fc75508f216ac2f485e719fe190405680b3016a131425086bf06921ab420d928b003e024c85280fb01ae0dc43f2824b0536104c4ea80a70fc20d9c71740d78bce1d542d58f7723de035c261967c81f708b407d8576803f19041a48847003e08320fdc7550b5618b415d8beb0a7904963aa809303f601a4393842281bf049435f847501bd049626095e32b7e024a06fc4c12bc61d542d585e70bd21904adf846f01be049404984a504ea1b6c5394267879609b20fdc5e90eaa024c36081c1874a2aaa0dcc0232abd037e0e081b9039207ec06f4255ae06115c5cb404d815e0132124c0d51d4508861598a0082230444b41421d865e0b420fdc4c10ba107b60f594071e32432c858803301f2014c2fe95d12172035423a965c83d74724a038fa71e32432c85880cd2b95077e95e9336837b130424041b18d6a5b2c71d41ad898a33ba0d4c48f0ce9069e35a88dd2dbe5a1427d415d8b8a10a2083d1ff18ed038e9138d8e8047038c011810707be0182083c10703f61954071866f0dfa1bdc01185a10c661c040ae847e8047038c38086f70caa0c3c595810700462cf4115418d84920fe4026415d8e021bf432a831105120572083c655014a041c1ef90b3061e1bf437b81fb031a038c3378e82831b029408383df2166195418783db0dfa1bdc0c68357167106361ef83db072233da0bbc5cb01e617ba083c0a50caa0c440bb847521660f9432a830d0dfa1bdc083818d09ba1904a3b41078dfa1bdc32a81fb0a5a041c2e585ba831b19541888daf003a05640bec451045d05de32a83110e0211ec37e82890046) (ReplayFast.packedGroup 6 0xbcc03d8979178e2f245e28a0d179a07543a4935684cf098c99780d7058636bc021813b00f2043449d8deb0a8a168413f8def2c19035e131851d098e035c31b8ca881af36bc13186b50a3a0d2413386df0daa021c2b082f30a36508426386bf265e09f424680c901ae25fc17a8b1300f509f61fc839b0375099e131851d098e36bc161831125fe4cb49e48ca884c716ac6d7826304ce141c35a851d0d5a1afc9a2828704fa190417385e70eaa16ac2f48de7265e12b41db92ff05650ad61468a9685670a341b38a96851b0d9c191427d84ce3acc3aa91fd04f90a1e3aa84a123fa12841338eb304fb1d5465b8e370a5e309c1fc426d85460a7a133c055013a32d2131c04300f204d402d8eb30bce1d542d5826304ce1aa41b5842f0c561904297426784ce09fc09d804300f2098c997805d05ea016409e85e90eaa16ac0d285731bde182c454895884cf36bc02180790a8a0432131c04300f2016423f8135063d05060a08c3e82eb00fc367412590c60a3a03dc12500f5039e04985db053e09c40ba8ee71eb2099c14d82992e5e3d34788826d04c6176c99c80e70cad09b601f863b1eb61ba491f924884cf3ccc14f81751dce17fc2e082710126176c31d8ebf10ce1ff413682631eb6483c66f8267000109b6138863b01f254f4517826787d23c42131ce3b267200b400f8dd282eb18ec0ba8f3304e200e459d8f5882eb024c31d82630b9a0a5c7a68f5902ea190410483a51eb654bc916417584c60a5c7a6972f01324abc0ba891b12220b2448a8257274e2462131c099054e09c4049809904ce015413142679eb200e431d94df1ea1098e0c785db012e182c13192c31d42256414385cb03b1098e30580970b5618b412b83ef27fa1d3c2608473000a2d920bac2971e9a05d4963800084a702dc3604231814e1efa112c62d0c565922111c7212cd903b6b2480ec84370a9c4b94219845a2d0c1c142078bb213d4675843f003a4b242d3865b2e761bc41a440238046479a100c5cd265507fe01f93ae83eb046cad841ed82660f4c515412586c60504460409f865a0cac024402d853e09c404f90970eda00b47aa92bd1bda017497c80a726a1027e0168f550eda4d0a016c1ed013e41bc8718051047a458c1df81ed005a07d414c812483eb07b4016876d24d9049671091632202027c0f6906f2446170401980630ec6223204fc1ed0066018c016806b0c7604949389163013e4402016c02d03db01ac0928218805b018c8b1802d00d609ca016cfd300d6422c0f6915303ea440414b91490bb200b43b681ff298e028c8ac817b25be458426a84730906456c31e88a483ff00b403587870ffe049494741fb89aa4b7a0fac02d0fee51ac31d877d23c641bc23290e283db014c035908b089a393a092cf550eda115422681ed22b6454c3208125041107b63b6844d290a454a04dcb41186a026a082c063020903360ec8fd7019a3f041928f9e83b3186c788418f8bb639520c1c183031e07420ebc4b1188d074e18691908393130c36f831c838f26e496741bb854e0a7a0dac3490be1064e14d829e831b18ac588416383a60e5418e415182a246b20afc13f193505468ba91a5218246bc3248291113e21d43da924b10ee3c120a1c27d20e905061988316822f45dc373917482031d6c2c0921681a31afc04e40cfa4820316369840e814f002c14f932f1b5e18b459691c700820274b9d8a0100aa04ec04283831c1e172c05c83f11f865a2a00cc041008a0a9a005c0a70eba105c053874f0eba1c7c31685ab00164f9c9b18253018a033c99782e926be0344020821a8017029c3ae800b013a1172005c00b014e1d3c3ae875b0c861c7c04e862d0202006465792a323f24d7c27b91cf03c24f341f786908033029c321811500161d3c3ae875b0e3e027431685ab165a4cbc99695bf057a4a4413193cd03920ba412b92b5038e0064067867517720fbc6f741018016029c321871f013a48940628e53046503463168140819f010c13640c58c5a4f9c2d58253014e1c7c9b1874f0eba32bc0a7935f18ae03a41128fa08017029c321809d0c5a002c3b692f500c60af4657932f01722c82005c0a70eba1c7c062800b00c60222062c09d03ad002e316800b165a029c38f85ab265a4d8c12980c5056a0ba2062c62d00162cb42d5932d04a6029c138932f0e9e1d749af81ff04260fbc00785dd214d002e053874f0eba190c04e862d04e632bc0a791f926664d7c2ed8e5502a20784062800b04e632bc9af821a818b09cc1f4829b182a2fcc7b290a722fa2cfc8b940a7814e027422240a78c5a033c05380430281029e04e80cf01a232bc8fc85db1caa05440f081e92666485c316827326be0154b9d80c523fe578c05382a7020230541f794a725b613f40df410184e60a9c02a82710c760404ba681ec8203381c13982710c764cdcb16803f040e1ebc43187830c2d029e125827304e2128404e829b0e0a46f405387e1024e304c61740d18b960822067c0c5019e053c04e828505c60ba48fc932d25ea485458281e9037e1dac3b68ba91b362a0a067c09d0c5a172c97a82e90579031631682b3018a033c1398caf029e4d7ca3c40cf8c5a4242062c62d018a050408d8daf008605340dd887f26660d5c0e9839f0639031604982730c5a0d541ab81d3018a095c6c882a0818b12a40a7409d9c6e)) (q (ReplayFast.packedGroup 6 0x45b450f8918815302d45f9876922f500c614f921726fe33bc068973b05b618b404282a904e25bd405480a70a06059c16e81bf149a2aec8d590bf1ef643b48c591a90b7e00c4874918882cf5bd4677862d010a02a428180a7053e485c9bf8b4301a20b142ed939f0542107c1578167003a00541b185ab17da09e46bd821522d9059e068829f0bb64e7c1538c99043102a6b7a8307058a0344316808505b62d0c14f921726fe176c9cf82a1055e059c15392f52a62051c28383630b56086409f93e705ee02a43dd849882cf176c9cf92f52a62051c28383630b56005400e834304f204fc0b382f70426148c5054307adea0a7c90b937f01a22d0c17ad0a90a3d0b7695b90cf21390b6e16285cb01a2289a162c2c5053e286cb9d874f256e17349cf90a500260054070823725ea175c15286d527160c741a38dde858b0a7c50d973b2e121d3c15382a10e0a172c99c80e1046e4bd42eb86d528de2dcc1c185f51c690b062d586af17d5079e0f39432831b1284160818d15750ade07481090219071632583210dd2171a0d4c1c5002236b208fcc3f0282575a010c32300420cc40d4409f813e047a0e1d4330386079a095c37b083102f609b812b0179045e08b9178832f15b425d4181862a07ca0a5d2b903c20f8c9c995ec821704240f0814b0b1602bc4c64109853e4b1c08482a1032e0a8a084d2c7053e042408581e1056e15fc0c09672857b015c2f942b7857a0b140cb82b7281d0b16690829e857b4b1c14f81091b6a4fca15bd2c7053e0f7448642b3816a0a7a158d3d724490a1e974857082431c7c090427d80222e92089c5c3022508a601c8228813f027c52b426780c633ca12dc0310bc108fe2e692ea8467168c3e3422985021fda10ac507046507ae2e5853e83cf046c1ac41df8c5a2c020e8cc311d4d070e589835702c506a618d83331ff105f62348496804301240108319064505de1208f1280a7014ca0f415787da02941f5412da1de443cb1d91a082030cbc194800e81df190418340d98a4211f2066c6050c1209d200bc351055e0742004c017001200449a84009853e00240968017019a0d4c023804b05460a9c080862d0216225406c83ff019d005e0858157025a010c025829f008e0a8c15381010012033400b80130022310c55488951be2195cb5e895901de427454e813f09b6172c99b84e504aa0c948cb40ef80960a7c02382a70546004cb5e812d01de03343aa86410b41055e14f804700960a8c153812d019a005c009874f07be055c10a808c82af012c14f8047025a010c0808009002604fc0ab9709078d055e15383df00c618b458b81a9215214ec0df8a4d03be07aa096c101004d041650085b51d410406004837b019903be02180470012033414f804b002600441538481027e066c1bd82a3054e03bc747825700f62e4c4f940ef8b1a12041f7826f18221be437f84ce801303bc06681e7001103be066829f0096010c0238015002203bc080809306ae4d4474f84ad2e762802080c0ef053e012c023801505862802077c04301de03340258011242a04046b8960d28ee27cc5c785f317ca08a471d410181de0334021809300224d4416d812d001503be066829f0096011c008810b023603bc082921525e20d7438f87270e5e05f42f988950aa6002c38181010a3d041614f804b008e3a3c077973b2a3903be06692ff01de1d5408286410951041614f804b008e3a3a077c0cd25fe0a7c02580471d1e4bfc161951c819b08fc00880470086012c077810510ba005414f82a707ae0c2c151824b075e5c9c83f8419257203dc3b4934502ee1d0c33a93c905ba1f844ec81c313c6300c0ab80cd06d22a3211fc0112de5070e51987e10d46278a0bbc23f03e5041607780552bd903be14f804b008e004415382a3038604141c1810b28ee095c1f796f305464f2420580ee820b070ca3b80110086012c83f8105053e011c15182a704ae096c133809b04fa5bcc0bb4267853e011c02582a304b6095c1538011239e4f240bb82670cea1bf437b83f684cf005c133427d802e1174133c10b07de1d3437b866f1d6105de00a829f008e012c151825706160414021817708ba37ac65782bc82ef012c70381050386011c021802d2c1a390403181d9019a221422b960720d104160e18011020a473c3d29476820b05dc0e1829f008e012c1518043002a0044b798e4128ee583412b830b1e8e381c0ec80cd125e24b41789081020a446a0bbc1c3053e011c02582a3054e1174085851d28ee05dc1e841c38086004442e829f008e012c15182a70086004c0088383027e0274b5e81c303ab09d43159582838722dc13a864113e6195a04dc09b005905de0089477008e03bcb7993c881df131c60840d78e4e3644254835c80f70a7c12b865680af015c1318759004d015e06b826305862b3c6d785ab0d364cbc02b873b01de05dc09d837f139a0e0418784bf265e56fc2ba807b2c1905de2d5826305862b3c02b873b01de07a406b8eb31b5e24ec6f586c10b425b5c0bb81c305620ba20bbcdaf04c60b0c18781e90b562b3c39d80ef0aea4cbc34d831f139a354403dc76b1f86145202bc263098e4cbc02b81770ade1bdc0dd405784c6015c1c0802680af099c13184c7265e035c5678daf094216ac17481a5127637ac36085a30b422c4cb6b849f08b611cc23481cd00ae) (q (ReplayFast.packedGroup 6 0xa7c1f28a2502d2051407640599d6636bc020816f0419013e14f805725ea173402c82a705463ebc02685db1c763fdc05286410e9e131426094a72bc6103c37c83ff0a3e048434b81f1086e034cb79845d0272013c14180e72bc237fc0374059809a176c71d8ff700ae4bd42e685070c8212843a786e30132357c26284c10e0a529caf183af05360f943f2805906c604fca988dff17963f845d6938d0e8a09849a08baa80b34da428f404d80ae023402c80b125ea357c2e585cd053e3fdca9882710b5618ec23c84c5098211d405980ad25d2578c365933704aa06fc8cb8325009902c614f805900ae02c407786f7006102c60468e770c82023414d82b907ca32d202cc08d00ae5c2405286410b561d3c0058445018a024c7598daf108e4f9402c85a3042e175c07983ad0ae20c4ca37816f054202c437b80ce80b30294759847927ca211c02c8daf00ae111400586410e9e4ce43848ff7294e4ba40b781630252033e01081f2818b015c0468445001619043a7863b0dc6176c6af93e926a24b0c99c8273266e3c3cb16812304e2090423c92410e0a081406b8150811b015cb84808d0016111406285db26a64d44139801b078d031602b808d088a002cb8480931d660f1c14f408d80ae5c242d5874f006202348f992b70b9a0f9400a92f5046e05a454e408d800a1d3c14f82a3011a0314381408d811a015c01881f10c820ffc34b84c5037d023602b81f10c8200c4002829f0546033c1ff83530d2e3fdc3a786f909ba3ebc1d7836309421314260846f011a04ec8cb8a4d266e09541928fe0811b3f0c54b400580ae03bc37b803101de1bdc3a7864100ae5c242d580050bb2175c2e592f503d60824b8c82d10e6a489422e9343043600b202bc6410b561d3c00f808d05ce02742018057051104ae2d785b50b4e0ee4b9d40f18fbe0a7c6448027179203c451e81ad191607249c081b718021e741c68c8302562fa20e4cad7138a0b2c2ae41adad82009a078c9c501e230940ed80a519161d040f28c83036e06b42a0857d10aa1fc456b8389179106b60d680f1184906b60f28c83080a04240f080a5035a072463e81ab016a56da0d6c1e5035907266458405138a0774a0885431092212c42a87db10e21fc40318b3527b22f241db8c0128624f04a0641b7817606b664181d71389060608492ce82d73fac4578fa482cf244449e8549128505461b1835f043a5794199844d1ffd052e00286b1267104de6c68656825f584493a41158bb207ea03dc07b06e103c60a5829e81cb04240e640c7ad825832048c2a1053d01ee1858225097501961538223111100c60f8806500621ca4b9c4031a52a07a40f88031290e0a7c04882a10236383c2e580c702da2c141a98eaf135a3af409f807a818f046c0d68360812300c4b8485ab0b9a02a497a9295153900c6b9d81f1053e00c495b80a9214a4e7c00a875b01e631641884031ae765c2414f85ab1d9e0a84018875b098a3af413b9217027e02ec0c04031869e0b1400b803104de190c3208a290985019603280a9053e0a9c162973b264a0a8400b970928de0244393834f07520bdc0db939312b10246054829f054e00c432082a1002e5c24a37864314520194162973b264a130c02a807b85ee2562032c031002e042400484c1026e12ca018c01701520a7c15082a72e1251bc6778065021200c409d8055027e107c03d403180124fa40184065858a5cec99280a9053e0a8415380172e1251bc03285d90302024417b839d0b5601540fa838300f60c0c0598487028a114c3d3409183022c34315888912b10196054829f054e02d4162801701520a7c15382a127d60194b9d93252e1251bc063856108ee5be42c7843d114202440a3837b030203c455d40c7858a005c054829f054e0a849f580652e1251bc072862b23fa12740638889213a29d41c140e5858a005c054829f054e0a849f580652e764c94b84946f01ca0c5417b8abb08f6540ca0b8b2b0122051c1bd80f1917a01ea072cb0d03010196b9d93252e1251bc97a90071abe019417b83a92df22c34516963905e615840a84031aaa200c2066c5b5060a09ba054d2b7002600448528017265e0a7c05486bf054a033413782c10c8218acac1841f054a09bc02a807a81534adc00a90a5002e27bc2e692c7265e0b1414f85ab2e125cec9cf86730bae176405480e507062a747c182a501e2302408a8a210a4601ea08ac95900f6074c29183391bd2092478140e5802e02a42e68cba81534e7c2eb9709256e004c85289ef0b9a0a7c32182a5046e09bc1cf803180aa289200bc2c5053e16ac31680d1002e190cb848031256e17349cf90a5002a4bd411b85d7054a2dcc0e48a9c80630154018404d8ab24dd2018c031002e0a7c15382a104ae0344162804d2dea02cc17a829f0542095c068973b2e1218b42d582af06860e0c9f3835302d61b847574031853e0a9c05a829f058a0a840538257009a5bd4018404d8982005a018c3f10426049a00bcb4305b60344162829f06c6485c9bf8031279201940649331025e4bd4a988259273e0a9c6af80170a0e04fc17b81450152013417d40a984262f1c2d88a96802f00c49e4829f01a204bc9cf82a71abe0194215921726fe4bd4a9880e5022a125c9988cef16860b6c3168085058a140423b80b50dba02a400b813705ee0b5a054c2a70152) (ReplayFast.packedGroup 6 0x24a00dc01b003b1afc2f4875504c647f4136847d0076045420f401b8d1a17a4131809300ce4d4400d801d095a09b406680e080574cbc037802b03f1019e049820902aa4b0a015d32f0c76019c95b91f3002200ac13893eb007601d4b7b808303aa0802041cb3b2c6101d68f980a9054a521c718406f853e4cbc2e68e37028a0822029c05300c3008c0d8800b287607e2029c29f0b9616ac13682a700a6018432a81b908624752030ccef00dd014e14f82a704c64a6c240405180a206ec03a8eed00c23fac02980230b96098c7e881b900aa33bc04a406180c23bb403ac0511f4a50e40288fa50b92096a030c0611fa201447d2813b01fa3e52030c0611fce1a740288fa50662014c1318bca80c3014c0288fa50b9205d40a38fd10662098c09e8daf2e763e542408061240a1ec49be820a80c301447d2954b01ba03647f240539952014c7f3806102b23f7a030c05300ea01847e88fe700a23e947768245110a09c4139406180ea3f4415488b500a23e942ec95bf093618dc235814b1fd60cc40ad8559164e09c42f98061265901d605c807500a63f9c028937d1dda115c0288fa50b923f1c7da85e524e617b40b5969e80eb014c011869b1fce01447d285c902ea3fac03a8eed06fe04ec14f8f95166e09c49848e6d1fca49447e240758d3601447d28457283a0dbc7da92731f89014e2f986bf0be61a6c02980b91dda01447d285c91fa206c47f58331030e1ec4435851302dd014e2f9869b00a23e947ef806303621afc7f58fd105860cc402981ff1dda020c7f24053889a014a028c05102e23ed42e693431dda08f4541405180a205c47da8165258e3e540118feb0b9a4d0c77692b7002a47cc1b18339064e3f647e296f709e60c2c96083d707ba08f41c18203049d01462e6816526863bb40b88fb500a2008c7f592b700564b1c7ca834102ee0ce47ec96f71f7a08f4155821f0f721de43fe80752b2a11347f390af1fbd05de0b292c70b9a4d0c55c91f32c1a05140f9417182ca4b1c7ca80231fd64adc00881a92de63f141a0864b064e1e520b2c1652e2a05dc7f58165258e3e547e88eed02e23f94123814f030a20247ef4177a58e06c441a4165a58e3e547e885cd1f6a05947f5823b02ee4d0c776417783623f9c01e805108ae4bcc3bd87ff084e17047f4416582ca3ed40bb932f1dd905de7e892c71f2a05dc7e2817124a23f920c2c5c5089a56d4aaa4177866634120b8cfd1258e3e5419985c511325a8434d8201118505be7f5952d1fc905a608481c682c704240d54159889600ee01d805507e105460a2972f2b3e0a5c459414581a25cec018939f0b9a0a5c1564137853e079400b83dd01a22c5c17a412b828e029a094c2f106ca0ec41c594308247103c1514121837e147c01640ff83624312041cdaf010503beb0482be81db091c95b817681af464c23c8df481a7326c54540cf96960baa063c89507e503160848be68163090c0318e9915da3c0c01192c31f020d041a5887707663d12056cf03200208e4808409b81724fa40ac40719c663b0a01bc071054100160d8800501de4b1c2d58651054618248ea8036811b06541f7406f804606c4049800b00e5008e35b96cd0d6e01bc011803080df015435b83830236172c707402593ce0b2c48d400d99de0092003c007001a01bc04d4007815a001c0068ee71eb2023478785cb0bb217c42f786410382024a003cf59001a001a056c00d0d6a38ecb8485af0b66175427d8f59000f001c23f409b890200362e58063053e02d405980e7256e3c4406292bc800f3b9c003800d0b9602c47a380ad1e1d003623a8ee7000e00e42e08f33001a03fc791400d8b9607dc2ed818f001a16ec32a814b0b961cbc3e282a306ba338a006c5db0b96181c301822b036a003411f8dcf0135001e01c85cb0b8218ec32180e70126190418081710bb6018c00392df1e6502c62e580b10c86024c32085ab0412176c1b540c5a5f23902058c5cb04124d146b840ad89120452046c6210ff2218c3fa91e508e63d44a61848300c6093431d84c7083235c2037d2af1ea601bc31e8f5880df01bc77380631eb602b400096271e2202347ac40ad81e2039c049829f031e066c25a8191030a0a941578462811b08a4799800100de3d6c0f796f71e9901be2d5806f034e38ec2ed809280df00b422989a680b3176c2f8802980b2013401483e507e1016601483e5004d00a684480590b9a169415382a128de0abc03793fd0b4e0234803802905ee031a046d7191cd65832037c7090b9a5cf202cc3df00b24224713813680b30f7c38485cd2e7a0162034cb1b057501662ed804d0be61d3402c8eb31abe4d4c996837f294e11f447d8e8b1b29016602685f30e9a01649db91cf00d2177c21186d51dae17ca02cc04d20de0b0c20f960900b20f7c03783e52c1901be0e9882b17ca0cc419d951d00010166026841f2c12074c4158523066e5c9cb06404d809a18b4027c055196901369fe85ab0e9e1284320812b00ae5c240268507009e01640d884c50982529c03780931b5e04f409893472b7e3d0c28f834d2d063c5446485cd075e117418782b480df1d3c0d894a7098a015c320829f058a07c408d806f0546103c70e83fe80df5c2495b939f002a08ca02cc04f009a06c4260847900ae0294320874f0e0a529c143870325d216a415c80590126)))) (q (q (ReplayFast.packedGroup 6 0x4294028403d80360a7c138863b2146003c0158299007a2cec8814049853e09c431d90c5009200ac14c803d16764442019c01b053e00cc01582a6806701c401981b102a60a7c09e83e9003609c4037886710d221943fe87b510d627c485190c51e2e1ba493a815f2d2a20ac10390bc80df006c14f82710c76093430b806f08ee384a038c29f07d209c495e90c28067011c1f4829f04e200cc86191a9280e376c22596c3231d00ce2e0803308ee011c1f4829f04e218ec03385fd049a219c43487fd0f6a27c4038812f1e2d01c614f82710c765b0c0384067853e09c485b919f280e22142258f752d86461a019c04707d2007414f82712182469ca03888508963df4b61918c803b00742a0801b053e09c431d803300ce01dc011806f257a02cc95b96b12192430a03bc033003a150400d807900de1c24852807680f3006c14f8033003a15040d893eb2e3a1c1c05a876880cf00cc00e854100360a7c13885ab07d2011c033972f00f206c42e593eb05423b3c23d971d00161c1c305809b28ce02d45699471193e0f24a0b8407099101e6033801d07d200cc2a0801b00de1c2403bc01b01a5019e2a0801b00461c240848033189a1da2019c54100360a7c138863b005e00cc01f806700ee01bc03c813b048643247bf4079805e019c03b803300360a7c1388c9b0ab101de01180351d31019e0338033007e006c14f82710c76003c82a86ed2191019e019802f00360a7c13880f70ab20cd418a81010046451a019c02f0a82006c14f82710c76430c63080332d624322019c63b005e430c14f82710036428c63788670ffa00d474c8f17004600cc0ae90c4806b04ec09e8231194900be852801d853e00ac153801b853e09c431d8085003a00bc02180530036430c8608f17218a00cc75288670ffa057200dc01b005f019c14f8271016600bc17c8f7f2d860254b139055257a04ec120915c805f019c01f829f05360074138863b00ee00bc01a8f390486221466e910b0362444201ac03f006900be7be802f221901de033829f010a09c403b81b1028e04f46464077853e02ccb618067007e0a6c138863b014e1efc03b8b3b2216112c8834077807e0a7c138863b01f2501c2ff823521ad019e14f829b003a0214138863b2186430483c85c10bfe3afc05988670ffa019cb61808d200204f4038c6991aad019e86185c10c763c5c0199275119e03fcb08402f8bfe30ea00ec29f00e20a6c00e80790b9200bc121825b0f561ebc8f1886308ee172414f82710c76501c03394db274204b2017c01d007e01dc038819d053e0a6c03c802f010a09c431d8f7f1e063ce47bd80470bfe06c424295510a6501de14f80710536007403c802f04e218ec28380831efe3c0c79c84770bfe00fc7ba80f900ee107479483871541020e14f801d04e231b2038c01b003b01e40178085053e4004041801d00a609b423e807128ce0e444ac811f027e584401d4083810a430c03c829f053611dc0419078810b0a7c14e802a810717fc14f82710c7611f414e8f17216e00cc0424079805e0a7c138863b00860a7414d80792186400483c813d08ee029c85b87bf078a3b7a03cc29f0086067414d80412d8600bc23b807920aa025409d813d22ba029c19881f280f3010c14f85c9008209c431d806710d21ed448780791abe4a04808402f853e09c431d802f00860104b61829d053602342e484772c4e0254033808310d244443da802304ce43fa04ad1b1231e008c0d8915d1cb246a2046d0792186020e01e8035853e09c431d8b3a805f03dc14f82710c7600d414e829b005e11dc04190c3216e41e483b80859dbe03e415483c527d220aa041c29f04e218ecb1380831efe3e0479c8023000e0cbc0a140838b920a7c138863b0486096ca0387af10c6019c8d881b11bb500d601580350036430a01ac02b006a014c015801d00a203dc14f82710c76006c23e8c0f167617dc83c8e33012e3a84813895880df033c08b4067a462044c884401b80360144037806701060f9c6a690548107006c021802b003a02c2033c06f0036010c015801d00ce020cb13834527d202b2041c06f00ce006c02882ed2c4e4152037c053008600740288f81236201bc0e993e921e208e4176401b80860074028801b00a63e0403781d308ae4fa413291aa80df46c47c0824307cd006e015801b00ce1564331806f01065cec0158337010a115c046813f19610236074802b14020a7a042c043005614cc7b0951d072209b2041c06f00ce010c015801d280e5a7c1928aed25860d2c1218f4480df010c015806f00ce3a64a03406f803a010c04993e90cc600ac028963329b659fc1498558808700ac029826300765cec0378083027a04ec02181352d860bf434c8559028257ec64d408380de098cb848eb3005605d4029801d00a2020c04285592001021631d8559218643140f7833f21462cec06d9079210e0e44137408380a600ac813826d04c65c246d78eb300560074082826a80df098cb848eb300560074138826b04f5019e015937c803b00ac71b8b43003a019c14f93a7054e0a8c0498481055e22540c7819480cf00747599709274e485c0058cef0eb602e49e38110803b04ac00e84810c5a2d0c90b874f037609b40428aed053e095c157808c803b4ea45a1803b03762b541d78ad906c65734558401b9c6e098c00d92c3003a) (ReplayFast.packedGroup 6 0x2442008d3450021004e53d8a8b13c205fc5434011804e001600280d10022015400a40118eaa01bc02b8005013a1ab42f485e70c820d2401a801f053e03441318093006e130c009801102a20a5c963809f14fa012449540378c8200f414f82a326661d2ca21831c8027179c05b8061054500160088937268a01bc00f82630c82015c2f480110bce0a7c02483a1006e00141b1827505820dfc01a8013153e07cc5478ab507de031461e869315650016037801f04c60a7c002868d051100de037801f04c619042f485e70eaa1afc356803d008a024a008d34500e200dc00880158eaa01bc02b809d0bd2179c3208349006a0a7c00f82a304c6024c1578259054e22540c78195020d0046037864100e200dc04e85e90d5a007c13180930422004400a96f3095a063c8f7403780e201bc00f82630c821d5401b85a1051100de00f82630c8217a42f387550e4e00dc0fc80451c8101c69a280d10f41004e15282a700264e2a037c7550036485c8fe803b00de4d1405f82c905c2258c251820312d101be3aa91fd0036080c55d40498eaa0b3c024801b00e600ea024c049013a101403784a100e1012601d82cf14c20b3c03b804d14ee007c03c81db0bce1d5414f85e90c82098c03a81f90546092c05b825300921a3412f8a630252299203ac6410bd212840ed82cf0bce10141b1827507ea00d43f78a6f10a2504403a4079880a25641e083c313be029453b4077859e10140378a6080eb13140bc40738942129c90b91fd14d501c635685e90d7e00ec026851d0bce1d54031801b003e19041318093007a39540c0828a80df01c41e1806e80e300ec0268ada80df147416785e70eaa1b8c35f85e90d5a15743168e37069200f400f803504c6024c72a818107de1da42b0835a80cf039c06a89968027004c95b400d827a04fc0498109027200242ed9281021a0bbc15b822f019208940b6800c80cb291448c84ab17e5014e0ed892080a30f8c2c240498b560692022c5ab01f5010e2d58562807f16ac29c403d8b56379a01bc5ab083500d62d5928a805f012c15b400f807e1b9c0154003801e0244017803b00061eb401a8f6b0362008c21881270bb219b40454035801e000c7b4803b00c63c4c01f869b006a3d3435f812708123d0495e9273046a3c9201ac03f048227c43d987fd254900be00781ba8007003c78980030be618ec7b4973b053e0a9c01f847908ea3d9c7af85fd119e34bc7b5400f80064adc9638011002a003c017864109821314962803b0152049c22281b10d5a3dac25694511e8100be963800f0be609fc01781b10d7e3dac7a683332c1900be2e685ef0bb2049c01d4003807600bc00180351e2600dc7a685cd007a024c6778bb500e500f656b906f0f1100de852807501dd00be7b0863d1ed1000e01a8f13258e3d8400181b11eca114c01d4003959a00dc01e8477159a3dac0078f691ec2483c01e845b0ffe1e1c01b8541197a3ba408180630c7a4d3405194af00fe01f40b985fb0086047441e8887000600bc7b140439ed23dac0078f61241e1fe44318037159a1fd401e80630c7a185c37294af0bf617e47748103269a01fc22d88230a8232f40178f6314aa272c27785251072046201ecf691ec23ab47af40379ed23d847b380351e262b3495287f910c61204031863d051e2cec7b58a5b1e6900d67b0803f1ed200dc7a680231ed600d47b3815d024a1fe201ac0351ec23da423b8f5f007e3ab201bcf61006e3dac0d88f6508a63e6a01bc241095d00d60fe81ba8067013401d4005803e0f84002814e805f365c23e402b81c64a92010c02103c204240318daf006600bc015830a805f0584298802e805704240f0811b029a36bc0198035005600741588d5f0a3e06f49b4403583c21d54043807b063a046c385403380c600840198035016a098a019c02b00c6008400e803500aa117405a92150a3e0392015c02103c2042400e802b0066015499d845c806b0a140444033821207840108063031200bc0158daf2e760c42017c8b1262a0222015c1e10312098a010c1e1005e00cc01a855f0aae062401b8263026236bc0f08109003a19d409080212bf2394418781970b5e196416340218042027c022802a806f07840c48033005e04c46d78109003a18ac2608b11008a11f40d88309006e06541ee83d90192591a01bc62b061200840ca831d250a125438f87552d0500d6019802f006e00d43158b110082120201ac01b1b5e3acc031801d006a213201bc033005e36bc75984c1053e00d60f081090b5602d498a80c3072e058c23f8535247611c42d285b526860c44010837928e500ce4bc8a8305c201545d4402f8212078400e85ab05c60ba40a6802d00b610540558263037d00ae0c582fc803b131405d801b805e010c852802b003a00dc00d829f04e218ecb5890c52186428c37490c88057007401b801b053e09c40fe83150ab10076017801d005600d2017c02f006e007400d829f27d633bc74c8aed0066176c116834b0d9a01944ac4037803a008c01b80611d3100de029801d004606c400587bf214a3292015c3e9005500ce4d68016803b0a7c13892bd003a00bc861401d803a006c14f82710c7600cc011805303625cbc005809b016600dc860869908ee3e3c0334037853e006c02985cb053200da019c033053e09c431d8049007a1ba486480392d62)) (q (ReplayFast.packedGroup 6 0x1fac43e887105aa588495d400d809a0044004864301e64e7c44a80348017002c00481ba801700440188444800f003c0034009801201046af8daf00bd002600680210016190c0048023214a004c2608063006a0a7c01d80172dea030414d933703be0d2c6ff8558801b0024005801f0042042402484c5098211e423a80470c8200cc04c80350076003400b96f50536491c3f2822706da03ac01f81bf05e6035a010c009027e002c004829f0a0e190c32084a1004642941b184c50982015401a803b001a005cb7a83af01820a6c3f28227298237fc54b40138016007c012400b8016002400986bf0061002e004803327d6015400c800b0026002435f81f0802700ec20f803500260084af181932661009601880088043004c00bc03524ba0a7a00ad3c90069004e0048ebd001b005c01a400b87e60a6c1f780b3113613fc01a4009802200cc33a80350c5a26dc14f8009015e009a004c29f006a18b400e8015053e015401a800b0126141c009862d136e018c019863b004215840598479003605f40068b1b26664d7c14d800900ca03b4465402180aa004c01980210482091c78d8f1d1e3e269437383771851008601a800b002600cc3b48021001a130401d96f5153239fa010c0df1505004e01a862d053e004c00ac29907d201a2009c2b3006a002c04985db002600340238139088e475c23c8bfd098236141d1812080270a7c01a800b0126063c28380550c5a00cc04c8b1b02924ccc9af81e90536084c03383091c5e004a004c0092379003e00a8020800f0014003825d02d1001e00281808003000400382bd0042015414f803500760a9c1518257009a0fba003c0011abe01046d7803500223c342f94003801600d2000cf5900ae018c0078ee70072001c7ab92a50ff2218c3fd884310d61ffc3c38001004a012c02985c117f6227475291e90b3a18ec0218f51243652ec001809706421a6c028817b1e7e028c2a780e92b8a41bcb42867d14060c3a012c05b001f00041f48f11001e000c14880250ab1003e00083e91e22001c7ab95651e66003c02b4007800200bc7a8806107d206640038f1112c23d6c66f87f50ffe1fe48f187b510c6492400195651e660b7c089802b254e156431d86e3070a0114a8e83ef268a5a12030c02f1ea217f40008ee700a6001c9558f5b0ff2218c0e780030086016a017c4771dce00bc0368f10805f000423b80071eb63b9c95587fb10d6014c0178f3f038a010c00140519dce0a5402892c700010146788859100a23902021c29724ed000602b80610002010c001806f00a60a5ca288f3f1dc6083a021c00100863b9c037c0610002001c7ad920f00c61fec3fc886b10c64ca40e5800280c3018c030406d80a23904176406180023c4400396271eb5016e78884f900a2390495e4057800e3d6a029cf331dce02042ff82812556303c9a687f523c60282028c1fd09f2004401a829f054e0a8c1578f11000e063c7ad96270002060c07385f2809f07840f28a928053172c01440078046001a024c1090179011652981d880870a540f740278212010a00cc7f3000b00540028045004e062c084805503c20a7c00c8051028a1a1409b82af0b0500560228027031607840a3932f0a8e016c14f8583011e005405380ca802b0114013818b0a8e032400a4045808a0424b5f829e808b0114084805503c2055c05a81a1009207c413186bf2551012608481e11372058c1bf973b1b72383c2e68122808b04240f0816103460f7414f403d93762c3433289bc806f0f4c099805303d9002618489d5001209f46814035809e1fca013c0110061006600c8015002200c400a8011053e51dcb6f81e3004e4294963819f0549009e14f8015121900662ae801905960b4c5c58ad6803300542088011004e2b6400a9477126200cc468801903622c544ac4019807651dc0198027003200d46ec80150136049a00cc03b28ee00cc008802715b2005414f801d00320634010932f05b2059c00d8dd9054e143c17f4035802a042c14f4027804e267c2ae4027802a1042012c007066e3d6a00ac1f3053e009c00a86a1196900560138033002a009416582e1004e00d402a89fe806b005401282cb05c2009c008803500aa2dd201ac02700aa00541ba802505960b8401383a10cca1cf401a857b05b2521c01b8b6b0076074403684a7085a116402b4035802a009c01282e107420dd4024803503a10096008829f004a01144b68061007a0f5c65a403d92de00f41f740618066009a022c015053e0b24022806107ae0f7c4d14061804e015401983ee808b005416480270022011402a89a0808b0094022873d0cca00541ba82c907f6009c02a81af0cfe015c441887910621f9c024857b05b2521c3ad8995007618940d980f509421b149a785511335015e9fa80498a1a00ea022c015004a009c02a8375006b00d401bcb4f2e7100960138015122a0b2402a8024804f005414f947707c60f941eb89db004e00dc48a82cd124500de008833d0cca51dc01e82cd131e0e344c3837b131e106412889d3006e273a01ec66512ba0e344ad837b083209444b48967006f142c249402785ca03c200ac29f004e013ca3b8ad707c60052013c04f004d00d616c93f90075009e008829f28ee0f941eb826913b60dec0088ad90cca236c56b947708320944b4c94651016124a00ac9df05a6) (q (ReplayFast.packedGroup 3 0xd40058003000e0004008844525ea0034014829e800f0044003819b009d000e000800b00124cbc0078daf00ba0154001874f07e60fbc00681e7237e2802006c009018d000e00580011b5e0154004932f001e26240e18033018d0006006809300060a7c02a8daf265e003400880090002117408d922525e21c2c38f822080030044b9d801d00aa36bc997806b001a00b400081b1027a006c28f94d9061e0a347664003801a141c001400d80760034005804d00aa00641f9400d80aa00ec00881f10032046c005804d07de3684006801500360044005801d003200dc1b183af0012043c4de89bb161a00f43a3840d0fda) (ReplayFast.packedGroup 1 0x2217cc00180110002176c9cf8023000a01540f88353001600d4316800d0ae201640ab400380aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34954 : (runProg 6 (evenMask 217) (s34954,get4 s34954 0) p34954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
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
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h42 h72 h76 h84 h88 h90 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34954 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7046,(R u1 Z3 1)⟩,⟨Z878,Z5099,Z878,Z878⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5690 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z6406,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3862,Z7215,(R u1 Z200 1)⟩,⟨Z1086,(R (R Z5227 u84 84) u90 90),Z1086,Z1086⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R Z5846 u42 42) u106 106),(R (R u102 (R Z1976 u98 98) 102) u118 118),(R (R u102 (R Z1976 u98 98) 102) u118 118)⟩,⟨(R u63 Z3025 63),Z6599,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4658 u42 42) u106 106),Z7429,(R (R Z482 u12 12) u42 42)⟩,⟨Z1261,(R (R (R Z5333 u42 42) u90 90) u106 106),Z1261,Z1261⟩,⟨Z2238,Z6067,Z2238,Z2238⟩,⟨Z3222,Z6739,Z3222,Z3222⟩⟩,⟨⟨Z702,(R (R Z4825 u72 72) u90 90),(R Z7728 u118 118),Z702⟩,⟨(R u76 Z1439 76),Z5487,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2491,Z6198,Z2491,Z2491⟩,⟨Z3375,Z6868,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,Z7095,(R u65 Z27 65)⟩,⟨Z939,Z5137,Z939,Z939⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R Z5733 u42 42) u106 106),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42)⟩,⟨(R u63 Z2820 63),Z6448,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3982 u72 72) u84 84),Z7240,(R Z270 u38 38)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5248 u84 84) u100 100),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2030,(R Z5947 u118 118),Z2030,Z2030⟩,⟨(R Z3093 u52 52),Z6632,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4764 u72 72),Z7574,(R u79 Z551 79)⟩,⟨Z1295,Z5372,Z1295,Z1295⟩,⟨Z2295,(R Z6096 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3250 127),Z6766,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R Z4857 u72 72),(R Z7801 u118 118),Z719⟩,⟨Z1492,(R Z5526 u90 90),Z1492,Z1492⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6220,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3458,Z6906,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,Z7119,(R u65 Z62 65)⟩,⟨(R u24 Z981 24),(R (R Z5177 u42 42) u106 106),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1813 u100 100),(R (R (R Z5768 u42 42) u100 100) u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2891 116),(R Z6488 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4176,Z7274,(R u79 Z340 79)⟩,⟨(R u24 Z1183 24),(R (R (R (R Z5270 u42 42) u84 84) u100 100) u106 106),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u102 Z2059 102),Z5995,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3120,Z6671,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4782 u72 72) u84 84),Z7629,(R u76 Z608 76)⟩,⟨Z1341,Z5411,Z1341,Z1341⟩,⟨Z2348,Z6124,Z2348,Z2348⟩,⟨(R u63 Z3268 63),Z6807,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1512,(R Z5565 u90 90),Z1512,Z1512⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6264,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3524,Z6959,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,Z7169,(R u65 Z126 65)⟩,⟨Z1063,(R (R Z5208 u84 84) u90 90),Z1063,Z1063⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R Z5822 u42 42) u106 106),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2961,(R Z6528 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4288 u42 42) u106 106),Z7336,(R u1 Z424 1)⟩,⟨(R u24 Z1199 24),(R Z5303 u84 84),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2133 u106 106),Z6031,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3175,Z6713,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4803 u72 72) u100 100),Z7678,(R u79 Z647 79)⟩,⟨Z1393,Z5442,Z1393,Z1393⟩,⟨(R Z2397 u106 106),(R Z6162 u118 118),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3317,Z6832,Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5059 u84 84) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1536,(R Z5615 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3596,Z7004,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3652,Z7052,(R u1 Z8 1)⟩,⟨Z888,(R Z5104 u90 90),Z888,Z888⟩,⟨(R u24 Z1623 24),Z5707,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2744 113),Z6419,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,Z7222,(R u65 Z225 65)⟩,⟨(R u24 Z1090 24),(R (R Z5232 u84 84) u90 90),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2004,(R (R Z5850 u42 42) u106 106),Z2004,Z2004⟩,⟨(R u127 Z3049 127),Z6608,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4694,Z7461,(R u76 Z486 76)⟩,⟨Z1280,(R Z5339 u90 90),Z1280,Z1280⟩,⟨Z2247,Z6072,Z2247,Z2247⟩,⟨(R Z3228 u118 118),Z6747,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z706,(R Z4836 u72 72),Z7771,Z706⟩,⟨Z1468,Z5504,Z1468,Z1468⟩,⟨Z2498,Z6203,Z2498,Z2498⟩,⟨Z3395,(R Z6879 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3703,Z7102,(R u65 Z34 65)⟩,⟨Z961,Z5143,Z961,Z961⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R Z5737 u42 42) u106 106),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),Z6459,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z281,(R (R Z3996 u72 72) u90 90),Z7244,Z281⟩,⟨Z1129,(R Z5255 u84 84),Z1129,Z1129⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨(R u116 Z3099 116),Z6639,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4769 u72 72) u84 84),Z7584,(R u76 Z593 76)⟩,⟨Z1299,(R Z5378 u100 100),Z1299,Z1299⟩,⟨Z2327,Z6102,Z2327,Z2327⟩,⟨(R u127 Z3254 127),Z6772,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,(R (R Z4862 u72 72) u100 100),(R Z7825 u118 118),Z723⟩,⟨Z1496,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6230,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R Z6915 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7127,(R u65 Z67 65)⟩,⟨(R Z994 u52 52),(R (R Z5194 u84 84) u90 90),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u34 Z1819 34),(R (R (R Z5772 u42 42) u100 100) u106 106),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u49 Z2920 49),Z6500,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4196 u84 84),Z7283,(R u79 Z346 79)⟩,⟨(R u24 Z1187 24),(R (R Z5275 u84 84) u100 100),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2083,Z6007,Z2083,Z2083⟩,⟨(R u63 Z3137 63),(R Z6682 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4788 u72 72),Z7638,(R u76 Z612 76)⟩,⟨Z1366,(R Z5419 u90 90),Z1366,Z1366⟩,⟨Z2364,Z6136,Z2364,Z2364⟩,⟨(R u63 Z3272 63),(R Z6816 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1516,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1516,Z1516⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6271,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3551,(R Z6969 u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,Z7176,(R u65 Z130 65)⟩,⟨Z1071,(R (R Z5212 u84 84) u100 100),Z1071,Z1071⟩,⟨(R u102 Z1899 102),Z5828,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2989 u42 42),Z6571,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4381 u90 90) u100 100),Z7365,(R u65 Z440 65)⟩,⟨(R u24 Z1204 24),(R Z5310 u84 84),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2191,Z6036,Z2191,Z2191⟩,⟨Z3195,Z6720,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R Z4809 u72 72),Z7698,(R u79 Z658 79)⟩,⟨Z1398,(R Z5454 u100 100),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6167,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z6837 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5063 u84 84) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1546,(R (R Z5635 u42 42) u106 106),Z1546,Z1546⟩,⟨(R u116 Z2684 116),Z6308,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3614,(R Z7020 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7061,(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5111 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1653 u88 88),(R Z5714 u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2774 u38 38),Z6428,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3877,Z7227,(R u65 Z233 65)⟩,⟨Z1094,(R (R Z5237 u84 84) u100 100),Z1094,Z1094⟩,⟨Z2010,Z5854,Z2010,Z2010⟩,⟨(R u127 Z3057 127),Z6614,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4751 u72 72) u84 84),Z7473,(R u15 Z529 15)⟩,⟨(R Z1286 u90 90),Z5352,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6080,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3235 63),Z6752,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z710,(R Z4848 u72 72),Z7781,Z710⟩,⟨Z1478,(R Z5509 u90 90),Z1478,Z1478⟩,⟨Z2505,Z6210,Z2505,Z2505⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7109,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z5147,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1782,Z5748,Z1782,Z1782⟩,⟨(R u127 Z2847 127),Z6468,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4020 u72 72),Z7260,(R u102 Z291 102)⟩,⟨Z1168,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1168,Z1168⟩,⟨Z2048,Z5966,Z2048,Z2048⟩,⟨(R u116 Z3108 116),Z6651,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4773 u72 72) u84 84),(R Z7603 u118 118),(R u76 Z600 76)⟩,⟨Z1303,(R (R Z5398 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2338,Z6107,Z2338,Z2338⟩,⟨(R u127 Z3258 127),Z6780,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4867 u72 72) u100 100),(R Z7832 u118 118),(R u15 Z734 15)⟩,⟨Z1501,(R Z5541 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z6242,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z6920,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R Z7150 u118 118),(R u1 Z91 1)⟩,⟨Z1045,(R (R Z5198 u84 84) u100 100),Z1045,Z1045⟩,⟨Z1827,(R Z5779 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2943 113),Z6508,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4210 u84 84),Z7289,(R u24 Z369 24)⟩,⟨(R u24 Z1191 24),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6015,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u127 Z3152 127),Z6687,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4795 u72 72),Z7653,(R u76 Z616 76)⟩,⟨Z1375,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1375,Z1375⟩,⟨(R u102 Z2376 102),Z6144,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3293 127),Z6821,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4894 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1520,(R Z5576 u90 90),Z1520,Z1520⟩,⟨Z2594,Z6279,Z2594,Z2594⟩,⟨Z3569,Z6975,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3847,Z7187,(R Z163 u12 12)⟩,⟨Z1076,(R Z5218 u84 84),Z1076,Z1076⟩,⟨Z1923,(R (R Z5838 u42 42) u106 106),Z1923,Z1923⟩,⟨(R Z3012 u106 106),Z6579,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4405 u90 90),Z7382,(R u65 Z449 65)⟩,⟨Z1236,Z5315,Z1236,Z1236⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨Z3201,(R Z6729 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z671,(R (R Z4813 u72 72) u90 90),Z7705,Z671⟩,⟨Z1405,Z5460,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6174,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,(R Z6854 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5072 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1550,(R (R Z5656 u42 42) u106 106),Z1550,Z1550⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z6330,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩,⟨Z3619,(R Z7032 u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3683,Z7070,(R u65 Z23 65)⟩,⟨Z935,Z5127,Z935,Z935⟩,⟨(R Z1657 u88 88),Z5726,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2778 u38 38),Z6436,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,Z3882,Z7234,Z247⟩,⟨Z1108,(R Z5243 u84 84),Z1108,Z1108⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨Z3068,(R Z6624 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4756 u72 72),Z7567,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1291,(R (R Z5366 u42 42) u106 106),Z1291,Z1291⟩,⟨(R u76 Z2275 76),Z6087,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3244 63),Z6759,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,(R Z4853 u72 72),(R Z7792 u118 118),Z715⟩,⟨Z1482,(R Z5517 u90 90),Z1482,Z1482⟩,⟨(R u49 Z2514 49),Z6215,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3424,Z6900,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3735,Z7113,(R u34 (R u1 Z42 1) 34)⟩,⟨Z973,(R (R Z5173 u42 42) u106 106),Z973,Z973⟩,⟨(R Z1789 u33 33),(R Z5764 u100 100),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2855,Z6479,Z2855,Z2855⟩⟩,⟨⟨Z300,(R Z4040 u72 72),Z7267,Z300⟩,⟨(R Z1177 u88 88),(R Z5265 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2052 u38 38),Z5982,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3113,Z6659,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4778 u72 72) u84 84),Z7617,(R u76 Z604 76)⟩,⟨Z1307,(R (R Z5402 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2343,Z6118,Z2343,Z2343⟩,⟨(R u127 Z3263 127),Z6786,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4880 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1506,(R (R Z5547 u90 90) u100 100),Z1506,Z1506⟩,⟨(R u113 Z2538 113),Z6252,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R Z7161 u118 118),(R u65 Z115 65)⟩,⟨Z1052,(R Z5204 u84 84),Z1052,Z1052⟩,⟨(R Z1843 u52 52),(R (R Z5817 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2953 113),Z6516,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,(R (R (R Z4228 u42 42) u84 84) u106 106),(R Z7305 u118 118),Z406⟩,⟨(R u24 Z1195 24),(R (R (R Z5296 u42 42) u84 84) u106 106),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2125,(R Z6024 u118 118),Z2125,Z2125⟩,⟨(R u127 Z3163 127),Z6699,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4799 u72 72) u90 90),Z7662,(R u15 Z622 15)⟩,⟨Z1388,(R Z5430 u90 90),Z1388,Z1388⟩,⟨Z2384,Z6151,Z2384,Z2384⟩,⟨(R u127 Z3297 127),(R Z6827 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4901 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1529,(R (R Z5601 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6288 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3585,Z6985,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3858,Z7195,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u24 Z1080 24),(R (R Z5222 u84 84) u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u102 Z1965 102),(R (R Z5842 u42 42) u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6587,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z465,(R (R Z4624 u42 42) u106 106),(R Z7421 u118 118),Z465⟩,⟨Z1248,(R Z5327 u90 90),Z1248,Z1248⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨Z3213,Z6733,Z3213,Z3213⟩⟩,⟨⟨Z690,(R (R (R (R Z4819 u42 42) u72 72) u90 90) u106 106),Z7717,Z690⟩,⟨(R Z1415 u12 12),(R (R (R Z5466 u42 42) u100 100) u106 106),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2475,Z6186,Z2475,Z2475⟩,⟨Z3357,(R Z6861 u118 118),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5083,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5668 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z6347,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3635,Z7040,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7048,(R u1 Z4 1)⟩,⟨Z885,Z5101,Z885,Z885⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5692 u42 42) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z6408,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3863,Z7216,(R u1 Z201 1)⟩,⟨(R u24 Z1087 24),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z1977,(R (R Z5847 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u63 Z3036 63),Z6600,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4660 u42 42) u106 106),Z7437,(R (R Z483 u12 12) u42 42)⟩,⟨Z1273,(R Z5334 u90 90),Z1273,Z1273⟩,⟨Z2240,Z6068,Z2240,Z2240⟩,⟨(R Z3224 u118 118),Z6741,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z703,(R Z4827 u72 72),Z7729,Z703⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5488 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2492,Z6199,Z2492,Z2492⟩,⟨Z3376,Z6874,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,Z7096,(R u65 Z28 65)⟩,⟨Z940,(R Z5138 u100 100),Z940,Z940⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R Z5734 u42 42) u106 106),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42)⟩,⟨(R u63 Z2824 63),Z6450,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z3984 u72 72) u84 84),Z7241,(R Z271 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5250 u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2035,Z5955,Z2035,Z2035⟩,⟨Z3094,Z6634,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),(R Z4765 u72 72),Z7577,(R u79 Z555 79)⟩,⟨Z1296,(R Z5374 u100 100),Z1296,Z1296⟩,⟨Z2300,Z6098,Z2300,Z2300⟩,⟨(R u127 Z3251 127),Z6767,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,(R Z4858 u72 72),Z7802,Z720⟩,⟨Z1493,(R Z5528 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2525 113),(R Z6226 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3460,Z6908,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3746,Z7121,(R u65 Z63 65)⟩,⟨(R u24 Z982 24),Z5189,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z1814 u100 100),(R (R (R Z5769 u42 42) u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2902 116),Z6491,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R Z7276 u118 118),(R u79 Z341 79)⟩,⟨(R u24 Z1184 24),(R (R Z5271 u84 84) u100 100),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2064,Z5996,Z2064,Z2064⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4783 u72 72) u84 84),(R Z7632 u118 118),(R u76 Z609 76)⟩,⟨Z1343,Z5413,Z1343,Z1343⟩,⟨Z2351,Z6126,Z2351,Z2351⟩,⟨(R u63 Z3269 63),Z6809,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1513,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2548 49),Z6267,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z6962,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7172 u118 118),(R u65 Z127 65)⟩,⟨Z1064,(R Z5209 u84 84),Z1064,Z1064⟩,⟨(R (R Z1894 u33 33) u38 38),Z5823,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2965,Z6530,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4342 u42 42) u106 106),Z7338,(R u1 Z426 1)⟩,⟨(R u24 Z1200 24),(R Z5307 u84 84),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2134 u106 106),Z6032,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3177,Z6714,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),(R Z4805 u72 72),(R Z7680 u118 118),(R u79 Z648 79)⟩,⟨Z1394,(R (R Z5447 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2401,(R Z6163 u118 118),Z2401,Z2401⟩,⟨Z3318,Z6833,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R Z5060 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1540,(R (R Z5632 u42 42) u106 106),Z1540,Z1540⟩,⟨(R u113 Z2635 113),Z6300,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3601,(R Z7007 u118 118),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3656,Z7055,(R u1 Z9 1)⟩,⟨Z889,(R (R Z5105 u90 90) u100 100),Z889,Z889⟩,⟨(R u24 Z1624 24),(R Z5709 u100 100),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2745 113),Z6420,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,Z7223,(R u65 Z226 65)⟩,⟨(R u24 Z1091 24),(R (R Z5234 u84 84) u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2006,(R (R Z5851 u42 42) u106 106),Z2006,Z2006⟩,⟨(R u127 Z3050 127),Z6610,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4696,Z7469,(R u76 Z496 76)⟩,⟨(R Z1282 u90 90),Z5341,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2248,Z6075,Z2248,Z2248⟩,⟨(R Z3229 u118 118),Z6748,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z707,(R Z4838 u72 72),Z7777,Z707⟩,⟨Z1469,Z5505,Z1469,Z1469⟩,⟨Z2501,Z6204,Z2501,Z2501⟩,⟨Z3397,Z6880,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3716,(R Z7105 u118 118),Z35⟩,⟨(R Z964 u84 84),Z5144,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1765,Z5741,Z1765,Z1765⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4000 u72 72),(R Z7246 u118 118),(R u102 Z282 102)⟩,⟨(R u24 Z1130 24),(R Z5256 u84 84),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2039,Z5962,Z2039,Z2039⟩,⟨Z3100,Z6640,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4770 u72 72) u84 84) u90 90),(R Z7586 u118 118),(R u76 Z594 76)⟩,⟨Z1300,(R Z5379 u100 100),Z1300,Z1300⟩,⟨Z2328,Z6103,Z2328,Z2328⟩,⟨(R u127 Z3255 127),Z6774,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4864 u72 72) u100 100),Z7826,(R u15 Z727 15)⟩,⟨Z1497,(R Z5537 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2529 113),Z6231,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z6916,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,Z7138,(R u65 Z69 65)⟩,⟨Z1023,(R Z5195 u84 84),Z1023,Z1023⟩,⟨(R u34 Z1820 34),(R (R (R Z5773 u42 42) u100 100) u106 106),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2921 49),Z6503,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4197 u84 84) u90 90),(R Z7285 u118 118),(R Z349 u72 72)⟩,⟨(R u24 Z1188 24),(R (R Z5276 u84 84) u100 100),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R (R Z2104 u33 33) u42 42),Z6008,(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 Z3139 63),(R Z6683 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4789 u72 72) u100 100),Z7639,(R u76 Z613 76)⟩,⟨Z1369,(R Z5420 u90 90),Z1369,Z1369⟩,⟨(R (R Z2369 u38 38) u42 42),Z6139,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3274 63),Z6817,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4889 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1517,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1517,Z1517⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6272,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3553,Z6970,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z7181,Z141⟩,⟨Z1072,(R Z5214 u84 84),Z1072,Z1072⟩,⟨(R u102 Z1900 102),Z5832,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2990 u42 42),Z6572,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4384 u90 90) u100 100),(R Z7368 u118 118),(R u65 Z441 65)⟩,⟨(R u24 Z1205 24),(R Z5311 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2203,Z6038,Z2203,Z2203⟩,⟨Z3196,Z6723,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4810 u72 72),Z7700,(R u79 Z659 79)⟩,⟨Z1399,Z5456,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z6838,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1547 u90 90),(R (R Z5637 u42 42) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6316,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3615,Z7021,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3666,(R Z7066 u118 118),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R Z5112 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1654 u88 88),(R Z5715 u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2775,Z6430,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7229,(R u65 Z237 65)⟩,⟨Z1095,(R Z5239 u84 84),Z1095,Z1095⟩,⟨Z2015,Z5857,Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z6615,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4752 u72 72),(R Z7481 u118 118),(R u15 Z531 15)⟩,⟨Z1287,(R (R Z5356 u42 42) u106 106),Z1287,Z1287⟩,⟨(R (R Z2266 u12 12) u42 42),Z6082,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3237 63),Z6753,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z711,(R (R Z4849 u72 72) u100 100),Z7787,Z711⟩,⟨Z1479,(R Z5510 u90 90),Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z6211,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,Z6890,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3725,Z7110,(R u34 (R u1 Z39 1) 34)⟩,⟨Z969,(R Z5155 u100 100),Z969,Z969⟩,⟨(R Z1786 u33 33),Z5749,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u127 Z2849 127),Z6472,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z292 102),(R (R (R Z4024 u42 42) u72 72) u106 106),(R Z7263 u118 118),(R u102 Z292 102)⟩,⟨Z1171,(R Z5262 u84 84),Z1171,Z1171⟩,⟨Z2049,Z5967,Z2049,Z2049⟩,⟨Z3109,Z6652,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4774 u72 72) u84 84) u100 100),Z7604,(R u76 Z601 76)⟩,⟨Z1304,(R (R Z5399 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2339,Z6108,Z2339,Z2339⟩,⟨(R u127 Z3259 127),Z6781,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4876 u42 42) u72 72) u106 106),(R Z7844 u118 118),(R u15 Z735 15)⟩,⟨Z1502,(R (R (R (R Z5544 u42 42) u90 90) u100 100) u106 106),Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6244,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z6924,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,Z7151,(R u1 Z92 1)⟩,⟨Z1046,(R Z5200 u84 84),Z1046,Z1046⟩,⟨(R u34 Z1829 34),(R Z5783 u100 100),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2946 113),Z6512,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4216 u84 84) u100 100),(R Z7292 u118 118),(R u24 Z370 24)⟩,⟨(R u24 Z1192 24),(R (R (R Z5293 u42 42) u84 84) u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2109 u33 33),Z6016,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u127 Z3153 127),Z6688,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4796 u72 72),Z7655,(R u76 Z617 76)⟩,⟨Z1376,(R Z5425 u90 90),Z1376,Z1376⟩,⟨Z2377,Z6147,Z2377,Z2377⟩,⟨(R u127 Z3294 127),Z6822,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4898 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1525,(R Z5577 u90 90),Z1525,Z1525⟩,⟨(R u49 Z2610 49),Z6280,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,Z6977,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z164,Z3848,Z7189,Z164⟩,⟨(R u24 Z1077 24),(R Z5219 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u102 Z1952 102),(R (R Z5839 u42 42) u106 106),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z3013 u90 90),Z6580,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4528 u42 42) u106 106),(R Z7390 u118 118),(R u65 Z450 65)⟩,⟨Z1238,Z5316,Z1238,Z1238⟩,⟨Z2214,Z6044,Z2214,Z2214⟩,⟨Z3203,Z6730,Z3203,Z3203⟩⟩,⟨⟨Z682,(R (R Z4815 u72 72) u90 90),Z7713,Z682⟩,⟨Z1407,Z5461,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6176,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z6855,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5074 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1552 u90 90),Z5659,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),Z6335,(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩,⟨Z3620,(R Z7036 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,Z7071,(R u65 Z24 65)⟩,⟨Z936,(R Z5128 u100 100),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5728,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u38 38),(R Z6442 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z3883,(R Z7236 u118 118),Z249⟩,⟨Z1110,(R Z5244 u84 84),Z1110,Z1110⟩,⟨Z2027,Z5886,Z2027,Z2027⟩,⟨Z3071,Z6627,Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4757 u72 72),Z7569,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1292,Z5369,Z1292,Z1292⟩,⟨(R u76 Z2278 76),Z6088,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3247 63),Z6760,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4854 u72 72),Z7793,Z716⟩,⟨Z1483,(R Z5520 u90 90),Z1483,Z1483⟩,⟨(R u49 Z2515 49),Z6216,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,Z6902,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7114,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),(R (R Z5174 u42 42) u106 106),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1791 u33 33),(R Z5765 u100 100),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2859,Z6480,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4162 u42 42) u106 106),(R Z7270 u118 118),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z5266 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2053 u38 38),Z5984,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z3114 116),(R Z6667 u118 118),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4779 u72 72) u84 84),(R Z7625 u118 118),(R u76 Z605 76)⟩,⟨Z1308,Z5404,Z1308,Z1308⟩,⟨Z2344,Z6120,Z2344,Z2344⟩,⟨Z3264,(R Z6791 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z744 79),(R Z4881 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1507,(R (R Z5550 u90 90) u100 100),Z1507,Z1507⟩,⟨(R u113 Z2540 113),Z6259,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z6933,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R Z7165 u118 118),(R u65 Z116 65)⟩,⟨Z1053,(R Z5205 u84 84),Z1053,Z1053⟩,⟨Z1871,(R (R Z5818 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2955 113),Z6519,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4232 u84 84),Z7331,(R u1 Z414 1)⟩,⟨(R u24 Z1196 24),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2128,Z6027,Z2128,Z2128⟩,⟨(R u127 Z3164 127),(R Z6710 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4800 u72 72),Z7668,(R u15 Z634 15)⟩,⟨Z1389,Z5432,Z1389,Z1389⟩,⟨(R u102 Z2388 102),Z6152,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3298 127),Z6828,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4902 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1530,Z5606,Z1530,Z1530⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6290,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3589,Z6988,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z7197,Z194⟩,⟨Z1082,(R (R Z5223 u84 84) u90 90),Z1082,Z1082⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R Z5843 u42 42) u106 106),(R (R u102 (R Z1971 u98 98) 102) u118 118),(R (R u102 (R Z1971 u98 98) 102) u118 118)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6588,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z476,(R (R Z4649 u42 42) u106 106),Z7422,Z476⟩,⟨Z1256,(R Z5328 u90 90),Z1256,Z1256⟩,⟨Z2229,Z6056,Z2229,Z2229⟩,⟨Z3215,Z6735,Z3215,Z3215⟩⟩,⟨⟨Z691,(R (R Z4820 u72 72) u90 90),Z7723,Z691⟩,⟨(R u76 Z1426 76),(R Z5469 u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2477,Z6188,Z2477,Z2477⟩,⟨Z3359,Z6864,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5087,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5671 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2705 49),Z6348,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3637,Z7041,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7049,(R u1 Z5 1)⟩,⟨Z886,(R Z5102 u90 90),Z886,Z886⟩,⟨Z1606,Z5698,Z1606,Z1606⟩,⟨(R u113 Z2739 113),Z6415,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3864,Z7218,(R u1 Z213 1)⟩,⟨(R u24 Z1088 24),(R (R Z5229 u84 84) u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z1978,(R (R Z5848 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z6603,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4664 u42 42) u106 106),(R Z7442 u118 118),(R Z484 u42 42)⟩,⟨Z1274,(R Z5335 u90 90),Z1274,Z1274⟩,⟨Z2241,Z6070,Z2241,Z2241⟩,⟨(R Z3225 u118 118),Z6744,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z704,(R (R (R Z4831 u42 42) u72 72) u106 106),(R Z7732 u118 118),Z704⟩,⟨Z1447,(R (R Z5490 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2496,Z6200,Z2496,Z2496⟩,⟨Z3378,(R Z6876 u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3699,Z7098,(R u65 Z31 65)⟩,⟨Z941,Z5140,Z941,Z941⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R Z5735 u42 42) u106 106),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u63 Z2826 63),Z6452,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3986 u72 72),Z7242,(R Z272 u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R Z5251 u42 42) u84 84) u106 106),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2036,Z5956,Z2036,Z2036⟩,⟨(R Z3096 u52 52),Z6635,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4767 u72 72),Z7581,(R u79 Z556 79)⟩,⟨Z1297,(R (R (R Z5375 u42 42) u100 100) u106 106),Z1297,Z1297⟩,⟨Z2319,Z6099,Z2319,Z2319⟩,⟨(R u127 Z3252 127),Z6768,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R (R Z4860 u72 72) u100 100),Z7819,Z721⟩,⟨Z1494,(R Z5531 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2526 113),(R Z6227 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z6910,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,Z7123,(R u65 Z64 65)⟩,⟨Z984,Z5192,Z984,Z984⟩,⟨(R Z1815 u100 100),(R (R (R Z5770 u42 42) u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6492,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4190 u84 84),Z7277,(R u79 Z343 79)⟩,⟨(R u24 Z1185 24),(R (R Z5273 u84 84) u100 100),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u102 Z2070 102),Z5999,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z3127 63),Z6674,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4784 u72 72),Z7634,(R u76 Z610 76)⟩,⟨Z1355,Z5414,Z1355,Z1355⟩,⟨Z2352,Z6128,Z2352,Z2352⟩,⟨(R u63 Z3270 63),Z6811,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4886 u42 42) u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1514,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1514,Z1514⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6268,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3536,Z6964,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3814,Z7173,(R u65 Z128 65)⟩,⟨Z1069,(R Z5210 u84 84),Z1069,Z1069⟩,⟨(R (R Z1896 u33 33) u38 38),Z5824,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2978,Z6531,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R Z7341 u118 118),(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),(R Z5308 u84 84),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2135,Z6034,Z2135,Z2135⟩,⟨Z3188,Z6718,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4806 u42 42) u72 72) u106 106),Z7681,(R u79 Z656 79)⟩,⟨Z1395,Z5450,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6164 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z6834,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R Z5061 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1541,(R (R Z5633 u42 42) u106 106),Z1541,Z1541⟩,⟨(R u113 Z2636 113),Z6302,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7016,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7056,(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5108 u42 42) u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1629,(R (R (R Z5710 u42 42) u100 100) u106 106),Z1629,Z1629⟩,⟨(R Z2750 u118 118),Z6423,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7225 u118 118),(R u65 Z227 65)⟩,⟨(R u24 Z1092 24),(R Z5235 u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2007,(R (R Z5852 u42 42) u106 106),Z2007,Z2007⟩,⟨(R u127 Z3051 127),Z6611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4708,Z7470,(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1283 u90 90),(R (R Z5345 u42 42) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2250,Z6078,Z2250,Z2250⟩,⟨(R u63 Z3232 63),Z6749,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z708,(R (R (R Z4842 u42 42) u72 72) u106 106),Z7778,Z708⟩,⟨Z1470,Z5506,Z1470,Z1470⟩,⟨Z2503,Z6207,Z2503,Z2503⟩,⟨Z3412,(R Z6883 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7106,(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z5145,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1770,Z5743,Z1770,Z1770⟩,⟨(R u127 Z2841 127),Z6463,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4006 u72 72),Z7247,(R u102 Z283 102)⟩,⟨Z1155,(R (R Z5258 u84 84) u100 100),Z1155,Z1155⟩,⟨Z2040,Z5963,Z2040,Z2040⟩,⟨(R u116 Z3105 116),(R Z6647 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4771 u72 72) u84 84),Z7587,(R u76 Z595 76)⟩,⟨Z1301,(R Z5380 u100 100),Z1301,Z1301⟩,⟨Z2329,Z6104,Z2329,Z2329⟩,⟨(R u127 Z3256 127),(R Z6777 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4865 u72 72) u100 100),(R Z7828 u118 118),(R u15 Z730 15)⟩,⟨Z1499,(R Z5538 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6232,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,Z6917,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3760,(R Z7143 u118 118),(R Z87 u98 98)⟩,⟨Z1025,(R Z5196 u84 84),Z1025,Z1025⟩,⟨(R u34 Z1822 34),(R Z5774 u100 100),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2932 49),Z6504,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4201 u84 84),Z7286,(R u24 Z365 24)⟩,⟨(R u24 Z1189 24),(R Z5288 u84 84),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6011,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 Z3140 63),(R Z6684 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4791 u72 72),(R Z7641 u118 118),(R u76 Z614 76)⟩,⟨Z1370,(R (R Z5421 u90 90) u100 100),Z1370,Z1370⟩,⟨(R (R Z2370 u38 38) u42 42),Z6140,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3291 127),Z6818,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4890 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1518,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1518,Z1518⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6275,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3560,Z6971,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z160,Z3829,Z7183,Z160⟩,⟨Z1074,(R (R (R Z5215 u42 42) u84 84) u106 106),Z1074,Z1074⟩,⟨(R u102 Z1901 102),Z5833,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2992,Z6575,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4396 u42 42) u90 90) u106 106),Z7378,(R u65 Z446 65)⟩,⟨(R u24 Z1206 24),(R Z5312 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2204,Z6039,Z2204,Z2204⟩,⟨Z3197,Z6724,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z4811 u72 72),Z7701,(R u79 Z660 79)⟩,⟨Z1401,(R (R Z5457 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6170,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,Z6849,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1548 u90 90),(R Z5653 u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6320,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,⟨Z3616,(R Z7029 u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,Z7067,(R u65 Z21 65)⟩,⟨Z917,(R Z5114 u90 90),Z917,Z917⟩,⟨Z1655,(R Z5716 u100 100),Z1655,Z1655⟩,⟨(R Z2776 u38 38),Z6432,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,Z7231,(R u65 Z238 65)⟩,⟨Z1096,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1096,Z1096⟩,⟨Z2016,Z5863,Z2016,Z2016⟩,⟨(R u127 Z3062 127),Z6616,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4753 u72 72),(R Z7484 u118 118),(R Z536 u12 12)⟩,⟨Z1289,Z5362,Z1289,Z1289⟩,⟨(R (R Z2268 u12 12) u42 42),Z6083,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3239 63),Z6755,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z713,(R Z4851 u72 72),(R Z7789 u118 118),Z713⟩,⟨Z1480,(R (R (R Z5514 u42 42) u90 90) u106 106),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z6212,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,Z6894,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7111,(R u1 Z40 1)⟩,⟨(R u24 Z971 24),(R Z5156 u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R Z1787 u33 33),Z5752,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u127 Z2850 127),Z6474,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4028 u72 72),Z7264,(R u102 Z293 102)⟩,⟨Z1174,(R Z5263 u84 84),Z1174,Z1174⟩,⟨Z2050,Z5968,Z2050,Z2050⟩,⟨(R u116 Z3111 116),Z6654,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4776 u72 72) u84 84),Z7611,(R u76 Z602 76)⟩,⟨Z1305,(R (R Z5400 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2341,Z6110,Z2341,Z2341⟩,⟨(R u127 Z3260 127),Z6782,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4877 u72 72),(R Z7848 u118 118),(R u15 Z741 15)⟩,⟨Z1503,(R (R Z5545 u90 90) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6246,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,Z6925,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R Z7156 u118 118),(R u1 Z102 1)⟩,⟨Z1048,(R (R (R Z5201 u42 42) u84 84) u106 106),Z1048,Z1048⟩,⟨(R u34 Z1831 34),(R Z5784 u100 100),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2947 113),Z6514,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4224 u84 84),Z7295,(R u24 Z372 24)⟩,⟨(R u24 Z1193 24),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2121,(R Z6022 u118 118),Z2121,Z2121⟩,⟨(R u127 Z3154 127),(R Z6695 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z618,(R Z4797 u72 72),(R Z7658 u118 118),Z618⟩,⟨Z1381,(R Z5427 u90 90),Z1381,Z1381⟩,⟨(R u102 Z2382 102),Z6148,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3295 127),Z6824,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4899 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1526,(R Z5583 u90 90),Z1526,Z1526⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6286 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3575,(R Z6980 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3849,Z7191,(R Z165 u12 12)⟩,⟨(R u24 Z1078 24),(R Z5220 u84 84),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u102 Z1954 102),(R (R Z5840 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6583,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4564 u42 42) u100 100) u106 106),(R Z7393 u118 118),(R u65 Z452 65)⟩,⟨Z1241,(R (R Z5320 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨Z3209,Z6731,Z3209,Z3209⟩⟩,⟨⟨Z688,(R (R (R Z4816 u72 72) u90 90) u100 100),Z7714,Z688⟩,⟨Z1409,Z5462,Z1409,Z1409⟩,⟨Z2454,Z6182,Z2454,Z2454⟩,⟨Z3353,Z6856,Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5077,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5661,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),Z6336,(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩,⟨Z3632,Z7037,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R Z7080 u118 118),(R u65 Z25 65)⟩,⟨Z937,Z5134,Z937,Z937⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5731,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6444 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z261,Z3885,Z7237,Z261⟩,⟨Z1119,(R Z5245 u84 84),Z1119,Z1119⟩,⟨Z2028,Z5931,Z2028,Z2028⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4758 u72 72) u100 100),Z7571,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1293,Z5370,Z1293,Z1293⟩,⟨(R u76 Z2287 76),(R Z6094 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3248 127),(R Z6762 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,(R Z4855 u72 72),(R Z7796 u118 118),Z717⟩,⟨Z1490,(R (R Z5522 u90 90) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6218,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3452,Z6904,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3741,(R Z7116 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z976 24),(R (R Z5175 u42 42) u106 106),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1808,(R Z5766 u100 100),Z1808,Z1808⟩,⟨(R u24 Z2875 24),(R Z6486 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4164 u42 42) u106 106),Z7272,(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R Z5267 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2056 u38 38),Z5985,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u116 Z3115 116),(R Z6668 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4780 u72 72) u84 84),Z7626,(R u76 Z606 76)⟩,⟨Z1309,Z5406,Z1309,Z1309⟩,⟨Z2345,Z6121,Z2345,Z2345⟩,⟨(R u63 Z3265 63),Z6792,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4882 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1510,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1510,Z1510⟩,⟨Z2541,Z6260,Z2541,Z2541⟩,⟨Z3514,Z6939,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,Z7166,(R u65 Z117 65)⟩,⟨Z1057,(R Z5206 u84 84),Z1057,Z1057⟩,⟨Z1885,(R (R Z5819 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u113 Z2956 113),(R Z6526 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4240 u84 84),Z7332,(R u1 Z415 1)⟩,⟨(R u24 Z1197 24),(R Z5299 u84 84),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2130 u106 106),Z6028,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3165 127),(R Z6711 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4801 u72 72),(R Z7671 u118 118),(R u79 Z645 79)⟩,⟨Z1390,(R (R Z5436 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u102 Z2389 102),Z6155,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3299 127),Z6830,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5057 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1534,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1534,Z1534⟩,⟨(R u113 Z2632 113),Z6291,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R Z6990 u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,(R Z7200 u118 118),(R u1 Z195 1)⟩,⟨Z1083,(R (R Z5224 u84 84) u90 90),Z1083,Z1083⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R Z5844 u42 42) u106 106),(R (R u102 (R Z1973 u98 98) 102) u118 118),(R (R u102 (R Z1973 u98 98) 102) u118 118)⟩,⟨Z3018,(R Z6595 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4652 u42 42) u106 106),Z7426,(R Z480 u12 12)⟩,⟨Z1259,(R Z5329 u90 90),Z1259,Z1259⟩,⟨Z2236,Z6059,Z2236,Z2236⟩,⟨Z3216,Z6736,Z3216,Z3216⟩⟩,⟨⟨Z694,(R (R Z4822 u72 72) u90 90),(R Z7725 u118 118),Z694⟩,⟨Z1427,(R Z5471 u100 100),Z1427,Z1427⟩,⟨Z2478,Z6190,Z2478,Z2478⟩,⟨Z3372,Z6865,Z3372,Z3372⟩⟩,⟨⟨Z864,(R Z5088 u90 90),Z864,Z864⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5688 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),Z6402,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z7042,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7051 u118 118),(R u1 Z6 1)⟩,⟨Z887,(R Z5103 u90 90),Z887,Z887⟩,⟨(R u24 Z1617 24),Z5704,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2743 113),Z6416,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7220,(R u65 Z221 65)⟩,⟨(R u24 Z1089 24),(R (R Z5231 u84 84) u90 90),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2002,(R (R Z5849 u42 42) u106 106),Z2002,Z2002⟩,⟨(R u127 Z3045 127),Z6607,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z4668 u42 42) u106 106),Z7454,(R (R Z485 u12 12) u42 42)⟩,⟨Z1277,(R Z5336 u90 90),Z1277,Z1277⟩,⟨Z2242,Z6071,Z2242,Z2242⟩,⟨(R Z3227 u118 118),(R Z6746 u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z705,(R Z4835 u72 72),Z7769,Z705⟩,⟨Z1452,(R (R Z5491 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2497,Z6202,Z2497,Z2497⟩,⟨Z3380,Z6877,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3701,Z7100,(R u65 Z32 65)⟩,⟨Z960,(R (R Z5141 u42 42) u106 106),Z960,Z960⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R Z5736 u42 42) u106 106),(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u127 Z2834 127),Z6458,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z273 u38 38),(R Z3992 u72 72),Z7243,(R Z273 u38 38)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5254 u84 84),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2037,Z5959,Z2037,Z2037⟩,⟨(R Z3097 u52 52),Z6636,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4768 u72 72) u84 84),Z7583,(R u79 Z557 79)⟩,⟨Z1298,(R Z5376 u100 100),Z1298,Z1298⟩,⟨Z2326,Z6100,Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z6770,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R (R (R (R Z4861 u42 42) u72 72) u100 100) u106 106),Z7823,Z722⟩,⟨Z1495,(R (R Z5532 u90 90) u100 100),Z1495,Z1495⟩,⟨(R u113 Z2527 113),(R Z6228 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z6912,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7126 u118 118),(R u65 Z66 65)⟩,⟨(R u24 Z987 24),(R Z5193 u84 84),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1817,(R (R (R Z5771 u42 42) u100 100) u106 106),Z1817,Z1817⟩,⟨Z2912,Z6499,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),(R Z4194 u84 84),(R Z7281 u118 118),(R u79 Z344 79)⟩,⟨(R u24 Z1186 24),(R (R Z5274 u84 84) u100 100),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R (R Z2081 u72 72) u100 100),Z6003,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u63 Z3128 63),Z6675,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4785 u72 72) u90 90),Z7636,(R u76 Z611 76)⟩,⟨Z1364,(R Z5418 u90 90),Z1364,Z1364⟩,⟨Z2358,Z6135,Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z6813,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1515,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1515,Z1515⟩,⟨(R u49 Z2550 49),Z6270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3547,Z6966,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,Z7175,(R u65 Z129 65)⟩,⟨Z1070,(R Z5211 u84 84),Z1070,Z1070⟩,⟨(R Z1897 u33 33),Z5825,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R Z2986 u42 42),Z6532,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4369 u90 90),(R Z7351 u118 118),(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),(R Z5309 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2189,Z6035,Z2189,Z2189⟩,⟨Z3194,Z6719,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R Z4807 u72 72),Z7684,(R u79 Z657 79)⟩,⟨Z1396,Z5453,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6166,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,Z6835,Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5062 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1542,(R (R Z5634 u42 42) u106 106),Z1542,Z1542⟩,⟨(R u116 Z2678 116),Z6304,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3613,Z7017,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3663,Z7057,(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5109 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1645,(R Z5713 u100 100),Z1645,Z1645⟩,⟨Z2768,Z6424,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3875,Z7226,(R u65 Z232 65)⟩,⟨Z1093,(R Z5236 u84 84),Z1093,Z1093⟩,⟨Z2009,Z5853,Z2009,Z2009⟩,⟨(R u127 Z3056 127),Z6612,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4720,(R Z7472 u118 118),(R u15 Z524 15)⟩,⟨(R Z1285 u90 90),Z5350,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2259,Z6079,Z2259,Z2259⟩,⟨(R u63 Z3234 63),Z6751,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,(R Z4846 u72 72),(R Z7780 u118 118),Z709⟩,⟨Z1471,Z5507,Z1471,Z1471⟩,⟨Z2504,Z6208,Z2504,Z2504⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3721,Z7107,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z5146,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1771,Z5746,Z1771,Z1771⟩,⟨(R u127 Z2846 127),Z6464,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z290,(R (R Z4012 u72 72) u100 100),Z7258,Z290⟩,⟨Z1167,(R Z5260 u84 84),Z1167,Z1167⟩,⟨Z2047,Z5964,Z2047,Z2047⟩,⟨(R u116 Z3106 116),(R Z6648 u118 118),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4772 u72 72) u84 84),Z7600,(R u76 Z599 76)⟩,⟨Z1302,Z5393,Z1302,Z1302⟩,⟨Z2330,Z6106,Z2330,Z2330⟩,⟨(R u127 Z3257 127),Z6778,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4866 u72 72) u100 100),Z7829,(R u15 Z731 15)⟩,⟨Z1500,(R Z5539 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6234,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,Z6919,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3761,Z7144,Z88⟩,⟨Z1038,(R Z5197 u84 84),Z1038,Z1038⟩,⟨Z1825,(R Z5775 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2940 113),Z6507,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R Z4204 u84 84),(R Z7288 u118 118),Z366⟩,⟨(R u24 Z1190 24),(R Z5289 u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6012,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u127 Z3151 127),Z6686,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4792 u42 42) u72 72) u106 106),Z7642,(R u76 Z615 76)⟩,⟨Z1371,(R Z5423 u90 90),Z1371,Z1371⟩,⟨(R (R Z2374 u38 38) u42 42),Z6143,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3292 127),Z6820,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4891 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,(R Z5573 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2576 113),Z6276,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3566,Z6973,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,(R Z7186 u118 118),(R Z162 u12 12)⟩,⟨Z1075,(R Z5217 u84 84),Z1075,Z1075⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨Z3002,Z6576,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),(R Z4397 u90 90),(R Z7381 u118 118),(R u65 Z447 65)⟩,⟨Z1235,(R Z5313 u90 90),Z1235,Z1235⟩,⟨Z2205,Z6040,Z2205,Z2205⟩,⟨Z3200,Z6726,Z3200,Z3200⟩⟩,⟨⟨Z669,(R Z4812 u72 72),(R Z7703 u118 118),Z669⟩,⟨Z1403,Z5458,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6172,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3328,Z6851,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1549 u90 90),Z5655,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z6328,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,⟨Z3618,Z7030,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7069,(R u65 Z22 65)⟩,⟨Z922,(R Z5117 u100 100),Z922,Z922⟩,⟨(R Z1656 u88 88),(R (R Z5725 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2777 u38 38),Z6435,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,Z7233,(R u65 Z239 65)⟩,⟨Z1107,(R Z5241 u84 84),Z1107,Z1107⟩,⟨Z2024,Z5864,Z2024,Z2024⟩,⟨(R u127 Z3063 127),(R Z6623 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4754 u72 72) u90 90),(R Z7488 u118 118),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1290,(R Z5363 u100 100),Z1290,Z1290⟩,⟨Z2274,Z6084,Z2274,Z2274⟩,⟨(R u63 Z3242 63),Z6757,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z714,(R (R (R Z4852 u42 42) u72 72) u106 106),Z7790,Z714⟩,⟨Z1481,(R Z5515 u90 90),Z1481,Z1481⟩,⟨(R u49 Z2511 49),Z6214,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z6899 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7112,(R u1 Z41 1)⟩,⟨Z972,(R (R Z5172 u42 42) u106 106),Z972,Z972⟩,⟨(R Z1788 u33 33),(R (R (R Z5761 u42 42) u100 100) u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u127 Z2852 127),Z6476,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4036 u72 72),Z7265,(R Z294 u72 72)⟩,⟨(R Z1176 u88 88),(R Z5264 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2051 u38 38),Z5980,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u116 Z3112 116),Z6655,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R u76 Z603 76),(R (R (R (R Z4777 u42 42) u72 72) u84 84) u106 106),Z7613,(R u76 Z603 76)⟩,⟨Z1306,(R (R Z5401 u42 42) u106 106),Z1306,Z1306⟩,⟨Z2342,Z6112,Z2342,Z2342⟩,⟨(R u127 Z3261 127),Z6785,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4879 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1504,(R (R Z5546 u90 90) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2537 113),Z6248,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z6930 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3765,Z7157,(R u1 Z104 1)⟩,⟨Z1051,(R Z5202 u84 84),Z1051,Z1051⟩,⟨(R u34 Z1833 34),(R Z5785 u100 100),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2952 113),Z6515,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z375,(R (R (R Z4225 u42 42) u84 84) u106 106),Z7300,Z375⟩,⟨(R u24 Z1194 24),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2122,(R Z6023 u118 118),Z2122,Z2122⟩,⟨(R u127 Z3162 127),(R Z6696 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4798 u72 72),Z7659,(R u15 Z621 15)⟩,⟨Z1382,(R Z5428 u90 90),Z1382,Z1382⟩,⟨(R u102 Z2383 102),Z6150,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3296 127),Z6825,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4900 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1528,(R Z5598 u100 100),Z1528,Z1528⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6287 u118 118),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3582,Z6981,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3854,Z7194,(R Z167 u12 12)⟩,⟨(R u24 Z1079 24),(R Z5221 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u102 Z1959 102),(R (R Z5841 u42 42) u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6584,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z4568 u100 100),(R Z7397 u118 118),Z459⟩,⟨Z1242,Z5324,Z1242,Z1242⟩,⟨Z2223,Z6052,Z2223,Z2223⟩,⟨Z3210,Z6732,Z3210,Z3210⟩⟩,⟨⟨Z689,(R (R Z4818 u72 72) u90 90),(R Z7716 u118 118),Z689⟩,⟨Z1412,Z5463,Z1412,Z1412⟩,⟨Z2465,Z6184,Z2465,Z2465⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5081 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5665 u42 42) u100 100) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,(R Z6343 u118 118),Z2700,Z2700⟩,⟨Z3633,Z7038,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7081,(R u65 Z26 65)⟩,⟨Z938,Z5136,Z938,Z938⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5732 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6446,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3886,Z7239,Z268⟩,⟨(R Z1123 u88 88),(R Z5247 u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2029,Z5935,Z2029,Z2029⟩,⟨(R Z3092 u52 52),Z6631,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4761 u42 42) u72 72) u106 106),Z7573,(R u79 Z550 79)⟩,⟨Z1294,Z5371,Z1294,Z1294⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6095 u118 118),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3249 127),Z6763,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,(R Z4856 u72 72),Z7798,Z718⟩,⟨Z1491,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1491,Z1491⟩,⟨(R u49 Z2520 49),Z6219,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3742,Z7117,(R u34 (R u1 Z45 1) 34)⟩,⟨Z978,(R (R Z5176 u42 42) u106 106),Z978,Z978⟩,⟨(R Z1812 u100 100),(R Z5767 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2880 u52 52),(R Z6487 u118 118),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,Z7273,(R u15 Z320 15)⟩,⟨Z1181,(R (R Z5269 u84 84) u100 100),Z1181,Z1181⟩,⟨(R u102 Z2058 102),Z5988,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z3117 116),Z6670,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4781 u72 72) u84 84),(R Z7628 u118 118),(R u76 Z607 76)⟩,⟨Z1311,Z5408,Z1311,Z1311⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨(R u63 Z3267 63),Z6806,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4883 u42 42) u72 72) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1511,(R Z5562 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2546 49),Z6263,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,(R Z6944 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7168 u118 118),(R u65 Z118 65)⟩,⟨Z1058,(R Z5207 u84 84),Z1058,Z1058⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z5820 u42 42) u106 106),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2958 113),(R Z6527 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4244 u84 84),Z7334,(R u1 Z421 1)⟩,⟨(R u24 Z1198 24),(R Z5301 u84 84),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R Z2131 u106 106),Z6030,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6712 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4802 u72 72),Z7672,(R u79 Z646 79)⟩,⟨Z1392,Z5439,Z1392,Z1392⟩,⟨(R u102 Z2394 102),Z6156,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3300 127),Z6831,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z5058 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1535,(R Z5613 u100 100),Z1535,Z1535⟩,⟨(R u113 Z2633 113),Z6292,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,Z7002,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3861,Z7201,(R u1 Z199 1)⟩,⟨Z1085,(R (R (R Z5225 u84 84) u90 90) u100 100),Z1085,Z1085⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R Z5845 u42 42) u106 106),(R (R u102 (R Z1975 u98 98) 102) u118 118),(R (R u102 (R Z1975 u98 98) 102) u118 118)⟩,⟨(R u63 Z3024 63),(R Z6596 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R Z4654 u42 42) u106 106),Z7427,(R (R Z481 u12 12) u42 42)⟩,⟨Z1260,(R (R Z5330 u90 90) u100 100),Z1260,Z1260⟩,⟨Z2237,Z6060,Z2237,Z2237⟩,⟨Z3219,Z6737,Z3219,Z3219⟩⟩,⟨⟨Z695,(R (R Z4823 u72 72) u90 90),Z7726,Z695⟩,⟨(R u76 Z1430 76),(R Z5472 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2479,Z6192,Z2479,Z2479⟩,⟨Z3373,(R Z6867 u118 118),Z3373,Z3373⟩⟩,⟨⟨Z875,Z5091,Z875,Z875⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5689 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),Z6404,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7044,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34954 ok34954)
