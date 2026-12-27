import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27180 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 7822239228152575868956) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 1004392886789505044) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484325) (lf 7748479269057321205780) (lf 16980484325) (lf 16980484325))) (node (node (lf 11342651529) (lf 981891931351760920) (lf 11342651529) (lf 11342651529)) (node (lf 57728185999369) (lf 9150666016837537234984) (lf 57728185999369) (lf 57728185999369)) (node (lf 1531270608053633044) (lf 1004406082137194534) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130791) (lf 118759872757816) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 878304194132918326) (lf 14161240211) (lf 14161240211)) (node (lf 1351829) (lf 9297978763947629002798) (lf 1351829) (lf 1351829)) (node (lf 1810525) (lf 129749620613176) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 12550643867) (lf 117657945423896) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 9150593986731289870426) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 118761350226002) (lf 1990887) (lf 1990887)) (lf 3260709))) (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 1315073083908046852) (lf 8265096193911231774748) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1062970471896088716) (lf 81370236452884) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974385) (lf 747687701855387684) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 1008913529384468508) (lf 11476885643) (lf 11476885643)) (node (lf 837765199679471754) (lf 119858981978166) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8117540287063797563540) (lf 105014501376038) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17249018073) (lf 103361072988220) (lf 17249018073) (lf 17249018073))) (node (node (lf 117108525670547) (lf 963883580894396494) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 9298113876334496874550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 122608700489796) (lf 139103322218715) (lf 139103322218715)) (lf 8657838145)) (node (node (lf 85837127663781805736280076) (lf 9150449835259330035736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 122604673761288) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 129757338239080) (lf 6778560549) (lf 6778560549)) (lf 3277107))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 117659019165736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8781650092016033906830) (lf 105014366765092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 8707709969688055742500) (lf 7986896979) (lf 7986896979))) (node (node (lf 1171471) (lf 1008913530189774888) (lf 1171471) (lf 1171471)) (node (lf 1071961176664227982) (lf 131954281152576) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1062954526829281322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 1062960569982451786) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 67623924949035) (lf 7896161339924160348238) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 122608834707526) (lf 778327) (lf 778327)) (lf 3285391)) (node (node (lf 778273) (lf 8855419023669752184856) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 1062954524547579912) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1062924286098735112) (lf 16577781927) (lf 16577781927)) (lf 3522881))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 8043645199630836695080) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 118760074936356) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980582629) (lf 972885282792177702) (lf 16980582629) (lf 16980582629))) (node (node (lf 87970460827784) (lf 14228414548) (lf 87970460827784) (lf 87970460827784)) (node (lf 12550856883) (lf 136353804124246) (lf 12550856883) (lf 12550856883)) (node (lf 9150593986187843240088) (lf 1062972119552196658) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16980353213)) (node (node (lf 119307280490633) (lf 8043483061248158040088) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559227) (lf 8855401042256591503444) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 1062960575552520266) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326229)) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 118760544960648) (lf 891817738975625228) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040960235) (lf 765693304271880212) (lf 16040960235) (lf 16040960235)) (lf 3244363)))) (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (node (lf 1581217) (lf 8264979100320919928860) (lf 1581217) (lf 1581217)) (node (lf 13624713357) (lf 1004396185324437524) (lf 13624713357) (lf 13624713357)) (node (lf 7584210991) (lf 8117450179329202356244) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 1135014318682636312) (lf 2885787659) (lf 2885787659)) (node (lf 92919873962120) (lf 105564793733166) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832804051) (lf 1004411579695415334) (lf 14832804051) (lf 14832804051)) (node (lf 16577880247) (lf 14496170040) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496403) (lf 1135014320695902262) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796951) (lf 7084387493895012302902) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725718605909) (lf 1004411581171810364) (lf 68725718605909) (lf 68725718605909)) (lf 1958079)) (node (node (lf 12550627467) (lf 136349643374616) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 9298276037806919712880) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1062972121699680338) (lf 1925315) (lf 1925315)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 8265105201110486532124) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523139599) (lf 122610043224084) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194665) (lf 972870989006585892) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155085) (lf 11275624488) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 138550679928886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672326) (lf 860285396771553322) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615707) (lf 1062968271932588092) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295441557) (lf 981901273039798307) (lf 14295441557) (lf 14295441557)) (node (lf 31339772715033) (lf 9150666024534118629430) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832853149) (lf 122610043617348) (lf 14832853149) (lf 14832853149)) (lf 17249050817)) (node (node (lf 103914386137229) (lf 8043708241229526974488) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459212463387459588) (lf 891817738707189768) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1876133) (lf 972867688592605192) (lf 1876133) (lf 1876133)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 136350717116456) (lf 100616656707719) (lf 100616656707719)) (node (lf 184725470322766) (lf 882810541331480612) (lf 184725470322766) (lf 184725470322766)) (node (lf 7718199347) (lf 90166933454884) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171595) (lf 11678277678) (lf 1171595) (lf 1171595)) (node (lf 7583834159) (lf 117661569302606) (lf 7583834159) (lf 7583834159)) (node (lf 136904298930391) (lf 1004410480989077554) (lf 136904298930391) (lf 136904298930391)) (node (lf 70926889492573) (lf 1062968273408983122) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 1135026965952036954) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 9298113889528636407886) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 108864469794886) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 188431) (lf 9298167903037351002136) (lf 188431) (lf 188431)) (node (lf 13893165191) (lf 860277698176778252) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642341) (lf 972870987395973132) (lf 66528037642341) (lf 66528037642341)) (lf 3227973))) (node (node (node (lf 1188963496369373188) (lf 3539327) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 31338833174537) (lf 8043708250025619996712) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929206034056162730178) (lf 1004423674189283364) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2040037) (lf 882798990016839722) (lf 2040037) (lf 2040037))) (node (node (lf 10738565256) (lf 15033720928) (lf 10738565256) (lf 10738565256)) (node (lf 16308986035) (lf 136354072559706) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278171) (lf 122608834625592) (lf 51133398278171) (lf 51133398278171)) (lf 1007711)) (node (node (lf 972861642219094152) (lf 92369177608216) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139100906021021) (lf 9150566961834990714964) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 122609640030288) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 1826959) (lf 113260167282716) (lf 1826959) (lf 1826959)) (node (lf 50033081278475) (lf 105012756348940) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250155) (lf 8117369114535909539860) (lf 16846250155) (lf 16846250155)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8265006121918684200988) (lf 319523) (lf 319523)) (node (lf 15906611397) (lf 122605479067668) (lf 15906611397) (lf 15906611397)) (node (lf 16175194319) (lf 118757188567060) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 878301993364799516) (lf 2885902347) (lf 2885902347)) (node (lf 1400875) (lf 131953073193006) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 91265841102886) (lf 14295916693) (lf 14295916693)) (node (lf 2039929) (lf 14496366648) (lf 2039929) (lf 2039929))) (node (node (lf 10182728842672787832836) (lf 981891933633462330) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 9297996782744185028662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555767837) (lf 122610043551804) (lf 53332555767837) (lf 53332555767837)) (lf 8658067569)) (node (node (lf 33537051025429) (lf 8043600154838469885976) (lf 33537051025429) (lf 33537051025429)) (node (lf 1153027620231151776) (lf 1004379691844468744) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1597603) (lf 129756869156972) (lf 1597603) (lf 1597603)) (lf 3359023))) (node (node (node (lf 2483134469) (lf 3228009) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 122605479460884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 118758262112292) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1206980094170578948) (lf 878297596123529256) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 891817740988891178) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255135803) (lf 107759119499332) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 1008922877850550356) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 9298140900131284402234) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 107759119622212) (lf 16980386013) (lf 16980386013)) (lf 17248952545)) (node (node (lf 6936696433977169445004) (lf 8265096191712208519192) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1745093) (lf 105012487913480) (lf 1745093) (lf 1745093)) (node (lf 7986815079) (lf 747672311913824264) (lf 7986815079) (lf 7986815079)) (lf 3277113))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707362447522) (lf 7084369471799921393704) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 909832139095752740) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990835) (lf 118758262505508) (lf 1990835) (lf 1990835))) (node (node (lf 11745222795) (lf 12214362166) (lf 11745222795) (lf 11745222795)) (node (lf 167133283991592) (lf 117661971955796) (lf 167133283991592) (lf 167133283991592)) (node (lf 15101272277) (lf 1004418177570586674) (lf 15101272277) (lf 15101272277)) (lf 14020102025499227422780)) (node (node (lf 31337759301653) (lf 1117024662070427760) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150620029082) (lf 9150548944137946316878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12987084341976450695248) (lf 111063492853834) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3178765)) (node (node (lf 1319063) (lf 6715371533333206204444) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 860280996711710732) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757368004648) (lf 1062926485121794060) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3162439))) (node (node (node (lf 11342520455) (lf 13087473688) (lf 11342520455) (lf 11342520455)) (node (lf 2751766537) (lf 8855392010868080934952) (lf 2751766537) (lf 2751766537)) (node (lf 8929206034056095482002) (lf 1062972118612672548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2072789) (lf 972885283060613162) (lf 2072789) (lf 2072789))) (node (node (lf 5570453523) (lf 16644333688) (lf 5570453523) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 138553498501216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357895706) (lf 122609640030264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105591)) (node (node (lf 1946378259) (lf 8855193843688383250456) (lf 1946378259) (lf 1946378259)) (node (lf 16980091037) (lf 8265123247394833252438) (lf 16980091037) (lf 16980091037)) (node (lf 876579) (lf 120952655151184) (lf 876579) (lf 876579)) (lf 3522845)) (node (node (lf 4362346525) (lf 123155772080156) (lf 4362346525) (lf 4362346525)) (node (lf 12175328513094792527882) (lf 118760074739724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788193594314408036) (lf 909808493555810324) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 8265069172313467502620) (lf 1368227) (lf 1368227)) (node (lf 129757137682628) (lf 1004410478975811604) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911055) (lf 8117513229723985657876) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 954870333855924252) (lf 11476770955) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 105565330604086) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14564368533) (lf 118760074952742) (lf 14564368533) (lf 14564368533)) (node (lf 1693423836756623416) (lf 8117450201319434911804) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 10182981046450943836164) (lf 1080969474624847936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855784546461073558) (lf 7896134305132256542774) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839366271999406669852) (lf 909834889686761540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8658034785)) (node (node (lf 51131384569877) (lf 7084387477402337886232) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 860278797419986952) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1062970471157170268) (lf 7047258181) (lf 7047258181)) (lf 3326257))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 56628003266567) (lf 102265856147496) (lf 56628003266567) (lf 56628003266567)) (node (lf 1071978770998051014) (lf 1004393987374891044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663541484) (lf 7453331372673524531236) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246859) (lf 927848736896958504) (lf 10537246859) (lf 10537246859)) (node (lf 131403384971407) (lf 116561118134336) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 990896932791222314) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 118760409989188) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 981902379597906006) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 8043735284817523802176) (lf 1531963) (lf 1531963)) (node (lf 9298167940976811344028) (lf 909835989198389318) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 8265105198911463276568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 122610043125768) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798663) (lf 118756383260680) (lf 7986798663) (lf 7986798663)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 102158438020455122562727954) (lf 122606553006116) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2040051) (lf 91264834273318) (lf 2040051) (lf 2040051))) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (node (lf 11289668611578869858322) (lf 136353669906516) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16711950553) (lf 1004423675128807474) (lf 16711950553) (lf 16711950553)) (lf 17249050861)) (node (node (lf 10330320810210796666888) (lf 6862891440528599253016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026781) (lf 9150566958536455831630) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450596896) (lf 122610043666506) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326221)) (node (node (lf 1269911) (lf 7895963154052764991516) (lf 1269911) (lf 1269911)) (node (lf 14564237449) (lf 122604942196748) (lf 14564237449) (lf 14564237449)) (node (lf 7315742795) (lf 8117306064141126238228) (lf 7315742795) (lf 7315742795)) (lf 3293511))) (node (node (node (lf 1122437) (lf 927831143637172248) (lf 1122437) (lf 1122437)) (node (lf 57727112224777) (lf 8265123222106065813544) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734814781461) (lf 1004400584578973734) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 118759201636402) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 14161191059) (lf 14161191059)) (node (lf 1466517) (lf 6863008546213539004462) (lf 1466517) (lf 1466517)) (node (lf 8191345281055680184474) (lf 120959097602104) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 6107127819) (lf 102264782405656) (lf 6107127819) (lf 6107127819)) (node (lf 516155) (lf 8855446079352376918102) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 14966128720) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 6510092321) (lf 6862972507520915324956) (lf 6510092321) (lf 6510092321)) (node (lf 13893197963) (lf 122604942589964) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441600868452) (lf 81370840236052) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375445))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 1319065) (lf 8855256896282189807644) (lf 1319065) (lf 1319065)) (node (lf 8634058124478159274122) (lf 860278798225293332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 972880883537641492) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 1008913529116033048) (lf 1138699) (lf 1138699)) (node (lf 92919941079177) (lf 9298239969427482083368) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531274456545656852) (lf 882810541465698342) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16712130775) (lf 118760409694264) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 927848737836482614) (lf 14161436819) (lf 14161436819)) (node (lf 103366039732372) (lf 7084387489496965791790) (lf 103366039732372) (lf 103366039732372)) (node (lf 53332555817045) (lf 129757338239032) (lf 53332555817045) (lf 53332555817045)) (lf 2023647)) (node (node (lf 14698127515) (lf 119856968712216) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 122610043732050) (lf 1892547) (lf 1892547)) (lf 3309861))) (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (node (lf 1315106069458231330) (lf 9150539909450900865052) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 129757137633420) (lf 122605479264276) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856946257) (lf 972868789983297572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13624369291) (lf 1080971123422527516) (lf 13624369291) (lf 13624369291)) (node (lf 1053944579064422562) (lf 123157516910646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1761367) (lf 122606687420454) (lf 1761367) (lf 1761367)) (node (lf 140754200477912) (lf 1062952873400860732) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14295408787) (lf 963883583041880142) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558569) (lf 8043744286519220420662) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890977949) (lf 1004418178778546244) (lf 123709890977949) (lf 123709890977949)) (lf 17249050873)) (node (node (lf 85837127663780156267462668) (lf 9298023787849274884120) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 1004406080123928584) (lf 1728707) (lf 1728707)) (node (lf 1941733) (lf 666607515399782408) (lf 1941733) (lf 1941733)) (lf 3309875))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192783) (lf 122606552809508) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 972885282657959972) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723147) (lf 1080956280485314600) (lf 5301723147) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 136352327729216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509781) (lf 122607492333618) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846119099) (lf 14496366672) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8043735292514105196622) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004418178912763974) (lf 778319) (lf 778319)) (lf 3318163)) (node (node (lf 221207) (lf 9150566928849641881624) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 1062972116733624328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 666609714423037964) (lf 15503777959) (lf 15503777959)) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (node (lf 3825541159) (lf 8855301938875533361192) (lf 3825541159) (lf 3825541159)) (node (lf 133605361377491) (lf 118758262431780) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582613) (lf 882796793409601574) (lf 16980582613) (lf 16980582613))) (node (node (lf 9530605704) (lf 14228676692) (lf 9530605704) (lf 9530605704)) (node (lf 12282388627) (lf 138552827412566) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 122608163455032) (lf 1794139) (lf 1794139)) (lf 9445872513899808129212)) (node (node (lf 720660063086346376) (lf 8264843990133075312664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 139101174472891) (lf 9298122900026426048596) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564909216) (lf 1062972121162809418) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375385)) (node (node (lf 1564823) (lf 100066027552796) (lf 1564823) (lf 1564823)) (node (lf 14497136776) (lf 1004411577950584844) (lf 14497136776) (lf 14497136776)) (node (lf 15906726091) (lf 972870987932844052) (lf 15906726091) (lf 15906726091)) (lf 3293515)))) (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 1843361) (lf 9297996768450533867548) (lf 1843361) (lf 1843361)) (node (lf 15906611403) (lf 860285395295158292) (lf 15906611403) (lf 15906611403)) (node (lf 7449731119) (lf 8117459186528457113620) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 10940022812) (lf 5033271307) (lf 5033271307)) (node (lf 92919873962120) (lf 116559910174766) (lf 92919873962120) (lf 92919873962120)) (node (lf 121510330785941) (lf 909832139229970470) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 6979977272) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074131) (lf 927848738104918074) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772698647) (lf 7822257256844736544822) (lf 31339772698647) (lf 31339772698647)) (node (lf 51133398294557) (lf 103360469008444) (lf 51133398294557) (lf 51133398294557)) (lf 9445859000902036996286)) (node (node (lf 14698111115) (lf 138548666662936) (lf 14698111115) (lf 14698111115)) (node (lf 8657575993) (lf 14497079391) (lf 8657575993) (lf 8657575993)) (node (lf 1925283) (lf 120960776134748) (lf 1925283) (lf 1925283)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 11342749829) (lf 8265123215508996046876) (lf 11342749829) (lf 11342749829)) (node (lf 61028331806791) (lf 990873288056496148) (lf 61028331806791) (lf 61028331806791)) (node (lf 70926084186193) (lf 972875387053162532) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1206980094170578948) (lf 11274838056) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 12617996332616565440534) (lf 105014769418282) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389615675) (lf 1062952873401057340) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312389) (lf 981901280086278228) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136297) (lf 9298239977124063477814) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 1004423676336767044) (lf 139103053766813) (lf 139103053766813)) (lf 17249018097)) (node (node (lf 121506572181645) (lf 8855364980474223640600) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459221259480481796) (lf 1004411577682149384) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15369543845) (lf 738665112659066888) (lf 15369543845) (lf 15369543845)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 1004410480049553444) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 1062939679261327396) (lf 2023667) (lf 2023667))) (node (node (lf 1171591) (lf 13087653934) (lf 1171591) (lf 1171591)) (node (lf 7583834153) (lf 123159127523406) (lf 7583834153) (lf 7583834153)) (node (lf 16711885015) (lf 891817741525762098) (lf 16711885015) (lf 16711885015)) (node (lf 68726792364093) (lf 120960775422044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429905047) (lf 1080987068958376032) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 8043744299713359953998) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 122608834904134) (lf 1827023) (lf 1827023)) (lf 3260681)) (node (node (lf 778263) (lf 9298275989428408090648) (lf 778263) (lf 778263)) (node (lf 15503909063) (lf 1004392886252634124) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 118756651499532) (lf 66528037642281) (lf 66528037642281)) (lf 3260741))) (node (node (node (lf 1188972292462395396) (lf 878287699444989976) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57728185999399) (lf 8855364989270316662824) (lf 57728185999399) (lf 57728185999399)) (node (lf 8043744303020015894674) (lf 105014367158308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040021) (lf 118758664765482) (lf 2040021) (lf 2040021))) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 138553095848026) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626072694859) (lf 122609103093816) (lf 67626072694859) (lf 67626072694859)) (lf 974943)) (node (node (lf 972865490711134344) (lf 6715371531134182948888) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12953559197) (lf 9298140914424935563348) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 14496292944) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 8191210140627507527822) (lf 116558702215196) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 58829979607051) (lf 76972189941772) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 8707664924895688933396) (lf 15772246187) (lf 15772246187)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 7822347314543632957468) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 846758098034458644) (lf 14832672909) (lf 14832672909)) (node (lf 16175194287) (lf 81370840432660) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 878304192388087836) (lf 5033385995) (lf 5033385995)) (node (lf 32438747488267) (lf 136351119769646) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832836821) (lf 122606687223846) (lf 14832836821) (lf 14832836821)) (node (lf 66528440295481) (lf 129756868476984) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83418980732527781374738436) (lf 1008913531397734458) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 7822284278442500816950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 122608163815484) (lf 68725987057693) (lf 68725987057693)) (lf 8658067553)) (node (node (lf 51129237069845) (lf 8264961083723387158552) (lf 51129237069845) (lf 51129237069845)) (node (lf 140750441922720) (lf 1004384089891045384) (lf 140750441922720) (lf 140750441922720)) (node (lf 8929278100447367282850) (lf 129757339123820) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3309929) (lf 4630618117) (lf 4630618117)) (node (lf 30239724216359) (lf 9298167905236374257692) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 1062954525352886292) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140753663541484) (lf 90166933258276) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 147336437276676) (lf 878301994170105896) (lf 147336437276676) (lf 147336437276676)) (node (lf 91277957943849737030778894) (lf 136351925076026) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 105014769614890) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599027) (lf 1062957271447371844) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910023) (lf 1080980471888609364) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023577) (lf 9298167921729048674362) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 122608700686404) (lf 15101304989) (lf 15101304989)) (lf 17248952513)) (node (node (lf 8117288054694580748428) (lf 8855392002071987912728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 74773166686216) (lf 1876165) (lf 1876165)) (node (lf 7047274567) (lf 74772159856648) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 8264961092519480180776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618214931) (lf 1004413778584485924) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 1062968270321975332) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 13087719478) (lf 13892706443) (lf 13892706443)) (node (lf 167133284139048) (lf 119860995244116) (lf 167133284139048) (lf 167133284139048)) (node (lf 123709622493337) (lf 118760075051058) (lf 123709622493337) (lf 123709622493337)) (lf 114852675792889672121417788)) (node (node (lf 18143619751945) (lf 1135043458626453624) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150619963546) (lf 9298122896727891165262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944728738600452128) (lf 111057050402890) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244301)) (node (node (lf 1319055) (lf 6862945485923151052828) (lf 1319055) (lf 1319055)) (node (lf 14564253893) (lf 860285394758287372) (lf 14564253893) (lf 14564253893)) (node (lf 13282196226605860028456) (lf 1062968268711362572) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3211591))) (node (node (node (lf 1122439) (lf 878297595049787416) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 9298113868637915480104) (lf 7046766629) (lf 7046766629)) (node (lf 1744981) (lf 860280998456541222) (lf 1744981) (lf 1744981)) (node (lf 1135043461781422292) (lf 882798992432857130) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10134659219) (lf 16644595832) (lf 10134659219) (lf 10134659219)) (node (lf 12685041829) (lf 136355548954736) (lf 12685041829) (lf 12685041829)) (node (lf 121510733439179) (lf 14496030776) (lf 121510733439179) (lf 121510733439179)) (lf 2105583)) (node (node (lf 1946378251) (lf 9150341748868272947224) (lf 1946378251) (lf 1946378251)) (node (lf 1135012671898730652) (lf 8855419057754612645974) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 122610311200848) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 6509830173) (lf 131951865233436) (lf 6509830173) (lf 6509830173)) (node (lf 12175328519691862294538) (lf 122610043158540) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1639371844329750628) (lf 81369229623316) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227987)))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 9150512887853136592924) (lf 1400995) (lf 1400995)) (node (lf 120959836651660) (lf 1004411578487455764) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911023) (lf 990910675210174484) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 963877533110681628) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 113261912113206) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14832804037) (lf 122610043371558) (lf 14832804037) (lf 14832804037)) (node (lf 13872528070710259417144) (lf 891816087292264508) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187332) (lf 954876376337989667) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1107989974220161190) (lf 8043708257722201391158) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441861148) (lf 1004413780731969604) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8658034753)) (node (node (lf 51131384569869) (lf 8043618169236979400728) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 1004393985495842824) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1062972122370768988) (lf 7047258149) (lf 7047258149)) (lf 3162419))) (node (node (node (lf 9463472261) (lf 3244397) (lf 9463472261) (lf 9463472261)) (node (lf 56628540137479) (lf 105564391079976) (lf 56628540137479) (lf 56628540137479)) (node (lf 999912930287337614) (lf 860280998322323492) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181843694) (lf 846766895268331556) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537246853) (lf 954870334661230632) (lf 10537246853) (lf 10537246853)) (node (lf 855780147877691534) (lf 117660629778496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191327264458147414166) (lf 1004423674591936554) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 1062968272469459012) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893331) (lf 1008923975214694486) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 8265096213702441074752) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 1004413780866187334) (lf 1826911) (lf 1826911)) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 8855401009271242670104) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834057990151) (lf 1004423672310235144) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 74773770665992) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 2751782949) (lf 8264979106917989695528) (lf 2751782949) (lf 2751782949)) (node (lf 102158438020456222074355730) (lf 945860936114782244) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980533461) (lf 118758396330022) (lf 16980533461) (lf 16980533461))) (node (node (lf 9597722761) (lf 13087801408) (lf 9597722761) (lf 9597722761)) (node (lf 11289920815357227327522) (lf 138552693194836) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 15101272217) (lf 105015306682418) (lf 15101272217) (lf 15101272217)) (lf 17249050845)) (node (node (lf 10330428900450345598996) (lf 7084252369413516525592) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723839311931) (lf 9298140911126400680014) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942040) (lf 1004423676739420234) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178773)) (node (node (lf 1269903) (lf 8043537106642709839900) (lf 1269903) (lf 1269903)) (node (lf 14497136836) (lf 1004406080392364044) (lf 14497136836) (lf 14497136836)) (node (lf 7315742763) (lf 747678905762365460) (lf 7315742763) (lf 7315742763)) (lf 3342663))) (node (node (node (lf 11342651529) (lf 954870333587488792) (lf 11342651529) (lf 11342651529)) (node (lf 3825541129) (lf 8855419032465845207080) (lf 3825541129) (lf 3825541129)) (node (lf 51132995510293) (lf 105014500982822) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798679) (lf 972880885550907442) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 12013723795) (lf 12013723795)) (node (lf 12684927125) (lf 7084369475098456277038) (lf 12684927125) (lf 12684927125)) (node (lf 9224371956933029675162) (lf 122610311200824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 6107389979) (lf 105563317338136) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 9150593984532266614870) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 129755190755408) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 10805813401) (lf 7084333436405832597532) (lf 10805813401) (lf 10805813401)) (node (lf 15772377291) (lf 1062954524816015372) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 1062930883168108564) (lf 16980484331) (lf 16980484331)) (lf 3391829))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 12953329817) (lf 9150404801462079504412) (lf 12953329817) (lf 12953329817)) (node (lf 14832722117) (lf 1004393986301149204) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 8117414150532183326740) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 1080971123154092056) (lf 1006739467) (lf 1006739467)) (node (lf 92919873962120) (lf 100067235512366) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564368595) (lf 1004410480183771174) (lf 14564368595) (lf 14564368595)) (node (lf 16712130743) (lf 107759119401016) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 963877534855512118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 882810542942093372) (lf 68725987057755) (lf 68725987057755)) (lf 2023615)) (node (node (lf 12550627475) (lf 123155503644696) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 9150666044325327929434) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 115461539561554) (lf 1892515) (lf 1892515)) (lf 3326245))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 9298113862040845713436) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523139655) (lf 1004418175557320724) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211049) (lf 747687705076613156) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624500363) (lf 1116999920441557020) (lf 13624500363) (lf 13624500363)) (node (lf 1053937981793255562) (lf 131953610063926) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426781003847) (lf 1062954526560845862) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 8117513251714218213436) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 1080977167783411747) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 8855401025763917086774) (lf 35737953558553) (lf 35737953558553)) (node (lf 14832853205) (lf 118760409694271) (lf 14832853205) (lf 14832853205)) (lf 17249050865)) (node (node (lf 85837127663781805736230924) (lf 7822347312344609701912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 882810539452432392) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901)) (lf 3326259))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 123156577386536) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271053890756686) (lf 860290893927120932) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8255332435) (lf 972888581192892452) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301723143) (lf 1080971124227833896) (lf 5301723143) (lf 5301723143)) (node (lf 4362461225) (lf 138551351017536) (lf 4362461225) (lf 4362461225)) (node (lf 14564384981) (lf 1004406082942500914) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 129756868477008) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8265096221399022469198) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 122610043633734) (lf 1843423) (lf 1843423)) (lf 3326211)) (node (node (lf 221199) (lf 9298140881439586730008) (lf 221199) (lf 221199)) (node (lf 14430101703) (lf 860268902083624972) (lf 14430101703) (lf 14430101703)) (node (lf 1108016365720617126) (lf 972867688861040652) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178821))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (node (lf 2751782921) (lf 9150449844055423057960) (lf 2751782921) (lf 2751782921)) (node (lf 120410953375891) (lf 122610043355172) (lf 120410953375891) (lf 120410953375891)) (node (lf 2072825) (lf 118758396723238) (lf 2072825) (lf 2072825))) (node (node (lf 10738581644) (lf 14362894422) (lf 10738581644) (lf 10738581644)) (node (lf 16308953267) (lf 123159932829786) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 107764957872184) (lf 51133398278219) (lf 51133398278219)) (lf 1056863)) (node (node (lf 7969714099905612644488) (lf 9150287705672744402968) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685107357) (lf 8265123246295321624660) (lf 12685107357) (lf 12685107357)) (node (lf 843877) (lf 115461539381328) (lf 843877) (lf 843877)) (lf 3408153)) (node (node (lf 1826967) (lf 102265050841116) (lf 1826967) (lf 1826967)) (node (lf 14497120392) (lf 909832137485139980) (lf 14497120392) (lf 14497120392)) (node (lf 15906726059) (lf 8117333085738890510356) (lf 15906726059) (lf 15906726059)) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 7600923335263932383260) (lf 15101075617) (lf 15101075617)) (node (lf 14832722061) (lf 1004400583371014164) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 972888580119150612) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885804043) (lf 13087506460) (lf 2885804043) (lf 2885804043)) (node (lf 11342758024) (lf 117659421818926) (lf 11342758024) (lf 11342758024)) (node (lf 14295916741) (lf 1004413778718703654) (lf 14295916741) (lf 14295916741)) (node (lf 16577781943) (lf 129749620490296) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 954870335869190202) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508519) (lf 8855274924974350483510) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725718605853) (lf 1004418178241675324) (lf 68725718605853) (lf 68725718605853)) (lf 2105473)) (node (node (lf 14698373275) (lf 7084369463003828371480) (lf 14698373275) (lf 14698373275)) (node (lf 96718788228421268288241696) (lf 14966128703) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 122610312216668) (lf 1990851) (lf 1990851)) (lf 3244331))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 15369314469) (lf 8855419025868775440412) (lf 15369314469) (lf 15369314469)) (node (lf 61028197556295) (lf 1004423673115541524) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194641) (lf 846766893926121508) (lf 7584194641) (lf 7584194641))) (node (node (lf 147335430619140) (lf 13087604776) (lf 147335430619140) (lf 147335430619140)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672278) (lf 882810541734133802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255332443) (lf 972888583340376132) (lf 8255332443) (lf 8255332443))) (node (node (lf 14295474325) (lf 1008922871206674467) (lf 14295474325) (lf 14295474325)) (node (lf 66524279136281) (lf 8265006138411358617658) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305045) (lf 107759119401023) (lf 15101305045) (lf 15101305045)) (lf 17249018081)) (node (node (lf 121508719730837) (lf 7896161310237346398232) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 909832137216704520) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 747672308692598792) (lf 1892455) (lf 1892455)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 6715398561528040243240) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 891817740586237988) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056435) (lf 972892979239469092) (lf 2056435) (lf 2056435))) (node (node (lf 1433743) (lf 12214255651) (lf 1433743) (lf 1433743)) (node (lf 167130062766120) (lf 131955220676686) (lf 167130062766120) (lf 167130062766120)) (node (lf 14564384921) (lf 1004411580500721714) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227553884) (lf 129756868477032) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7896026202252887867526) (lf 1117015865977405536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 8265105228598277226574) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 1062958376529264710) (lf 1843297) (lf 1843297)) (lf 3293449)) (node (node (lf 86441664369572614215221262) (lf 92369446043676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 860278797688422412) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 972885281047347212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 878294296514854936) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 8043735271623384268840) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929188018558074372242) (lf 122606553202724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980418773) (lf 972880885014036522) (lf 16980418773) (lf 16980418773))) (node (node (lf 3422724115) (lf 16107462768) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 131956428636256) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 6375997496) (lf 50033349713947) (lf 50033349713947)) (lf 115457138689183988937637950)) (node (node (lf 972865490711117960) (lf 7084306412609045069848) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16980123837) (lf 9150593983432754987092) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 14967046224) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 1318945) (lf 117658213859356) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 122604942393356) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941613) (lf 882786895388934164) (lf 1941613) (lf 1941613)) (lf 3211601)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 7896134290838605381660) (lf 417827) (lf 417827)) (node (lf 15906414733) (lf 1004406080929234964) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 1062930883168305172) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 927831143905607708) (lf 5033517067) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 138550143057966) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510599237781) (lf 945860936248999974) (lf 121510599237781) (lf 121510599237781)) (node (lf 70926621024313) (lf 129749620686904) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182981046451145187346) (lf 1135014320964337722) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 93696104730988573316399126) (lf 8043645207327418089526) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 891820491177246788) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521)) (node (node (lf 33537050976269) (lf 9150404799263056248856) (lf 33537050976269) (lf 33537050976269)) (node (lf 565315) (lf 860277697908342792) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 120959097700444) (lf 1876069) (lf 1876069)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3342697) (lf 2483200005) (lf 2483200005)) (node (lf 25841275035655) (lf 95668786282536) (lf 25841275035655) (lf 25841275035655)) (node (lf 100949364644899552838074382) (lf 1062972117538930708) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663541484) (lf 1062939679261130788) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246859) (lf 878304193193394216) (lf 10537246859) (lf 10537246859)) (node (lf 96218744414351) (lf 138550948364346) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 93464864358442) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 972892981386952772) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691192343) (lf 1135023667417153620) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 7896134310629814681664) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832803997) (lf 1062957277017636932) (lf 14832803997) (lf 14832803997)) (lf 17248821441)) (node (node (lf 8117414157133615939732) (lf 9298113859841822457880) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 122604673957896) (lf 1613957) (lf 1613957)) (node (lf 7047274535) (lf 118756383064072) (lf 7047274535) (lf 7047274535)) (lf 3522875))) (node (node (node (lf 2617434119) (lf 3375485) (lf 2617434119) (lf 2617434119)) (node (lf 8486322021408760414342) (lf 8855256902879259574312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102157552558725185994768402) (lf 105014366961700) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980582643) (lf 1062939679261524004) (lf 16980582643) (lf 16980582643))) (node (node (lf 11745222791) (lf 12483584058) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 122610043469874) (lf 16711885013) (lf 16711885013)) (lf 14020102025498287898684)) (node (node (lf 31338296188949) (lf 85772107743256) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 8265123242996786741326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 1004418179181199434) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260685)) (node (node (lf 1564833) (lf 7084306414808068325404) (lf 1564833) (lf 1564833)) (node (lf 13356277897) (lf 1004400582834143244) (lf 13356277897) (lf 13356277897)) (node (lf 1925227) (lf 738671706507608084) (lf 1925227) (lf 1925227)) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 878301993096364056) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833158153) (lf 8043744278822639026216) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132995625029) (lf 1004396186532397094) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 118758665158698) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (node (lf 1548467) (lf 138554572243056) (lf 1548467) (lf 1548467)) (node (lf 138003542139083) (lf 14497079352) (lf 138003542139083) (lf 138003542139083)) (lf 2105567)) (node (node (lf 3959660571) (lf 95667712540696) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 9150566962934502342742) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 12818645072) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 4362346521) (lf 136349911810076) (lf 4362346521) (lf 4362346521)) (node (lf 14698537163) (lf 1004423672578670604) (lf 14698537163) (lf 14698537163)) (node (lf 1639378441600868458) (lf 118757188370452) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277139)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 7896161312436369653788) (lf 1466531) (lf 1466531)) (node (lf 129755929673868) (lf 1004413777510744084) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040714415) (lf 1062968269248233492) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 11476787339) (lf 11476787339)) (node (lf 102816082649227) (lf 116560447045686) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832803989) (lf 990896932522786854) (lf 14832803989) (lf 14832803989)) (node (lf 1693423836756508728) (lf 8117477222917199183932) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 10268876947) (lf 954876381639639118) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220161174) (lf 8855392018564662329398) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709890978005) (lf 107764957970500) (lf 123709890978005) (lf 123709890978005)) (lf 8657969249)) (node (node (lf 85837127537679366701088780) (lf 8043645190834743672856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 860285394489851912) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 129755190755432) (lf 7315693637) (lf 7315693637)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 113260972589096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1071978770998050958) (lf 860285396368900132) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17181843692) (lf 972880884611383332) (lf 17181843692) (lf 17181843692))) (node (node (lf 1155205) (lf 963877533915988008) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260774) (lf 119859653066816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061571222) (lf 105014769811498) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 1062957271447568452) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 1008923977362178134) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 8043744292016778559552) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 108864469598278) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 270363) (lf 9298122867041077215256) (lf 270363) (lf 270363)) (node (lf 56630687883271) (lf 105012488110088) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 1062924286098538504) (lf 16040911015) (lf 16040911015)) (lf 3440961))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 7822284270745919422504) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410953392339) (lf 1004418176631062564) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072819) (lf 91266444886054) (lf 2072819) (lf 2072819))) (node (node (lf 10805682313) (lf 13825761358) (lf 10805682313) (lf 10805682313)) (node (lf 11289920813158002606098) (lf 123159664394326) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 136904298930329) (lf 122607492726834) (lf 136904298930329) (lf 136904298930329)) (lf 16980484317)) (node (node (lf 10330428900450345598984) (lf 7600761203478323494936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 8043744303011894837332) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714764448) (lf 111063493050442) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277077)) (node (node (lf 1564827) (lf 8264898035527627112476) (lf 1564827) (lf 1564827)) (node (lf 118760544960648) (lf 882810539720867852) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449960491) (lf 972868788909555732) (lf 7449960491) (lf 7449960491)) (lf 3162443))) (node (node (node (lf 1253513) (lf 963859940656201752) (lf 1253513) (lf 1253513)) (node (lf 7046897705) (lf 8855446054063609479208) (lf 7046897705) (lf 7046897705)) (node (lf 1531274456545771588) (lf 122606687027238) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 7986667575) (lf 972885283597484082) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 1548453) (lf 7822239238048180518958) (lf 1548453) (lf 1548453)) (node (lf 9224371956933029609626) (lf 12818645048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 10537361555) (lf 113259898847256) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 9150666042126304673878) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 129749620613200) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 1319069) (lf 9297942725255005323292) (lf 1319069) (lf 1319069)) (node (lf 14698504331) (lf 1062972117002059788) (lf 14698504331) (lf 14698504331)) (node (lf 16175177957) (lf 7305757411287486660628) (lf 16175177957) (lf 16175177957)) (lf 3424597))))) (node (node (node (node (node (lf 286725) (lf 3539287) (lf 286725) (lf 286725)) (node (lf 15100813465) (lf 9297978754052024352796) (lf 15100813465) (lf 15100813465)) (node (lf 15906463941) (lf 860280997248581652) (lf 15906463941) (lf 15906463941)) (node (lf 7584211023) (lf 972885281584218132) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812045835) (lf 1116999920173121560) (lf 1812045835) (lf 1812045835)) (node (lf 11342758052) (lf 102266258800686) (lf 11342758052) (lf 11342758052)) (node (lf 119311307530389) (lf 891817740720455718) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880279) (lf 118760543928376) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 1008913531129298998) (lf 1220629) (lf 1220629)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004410481660166204) (lf 53332555816989) (lf 53332555816989)) (lf 1958111)) (node (node (lf 14698111123) (lf 131951596797976) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 9298240000213807661152) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 122609640210514) (lf 1990891) (lf 1990891)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 10773348921001831055364) (lf 8043744272225569259548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 61028331806795) (lf 118760074805268) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722695761) (lf 6936741473815424745508) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 1135014318951071772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053944578863022218) (lf 136351656640566) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 1062972118746890278) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615731) (lf 118759873118268) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876933) (lf 1135020366734786638) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 8265123229802647207990) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 118760409915460) (lf 16980353243) (lf 16980353243)) (lf 17249050849)) (node (node (lf 103914386186381) (lf 7896134288639582126104) (lf 103914386186381) (lf 103914386186381)) (node (lf 1459221260487139394) (lf 1004410478170505224) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1876165) (lf 738665109437841416) (lf 1876165) (lf 1876165)) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 131952670539816) (lf 127005338443943) (lf 127005338443943)) (node (lf 184724396580942) (lf 1004406082002976804) (lf 184724396580942) (lf 184724396580942)) (node (lf 8255332403) (lf 118758262308900) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301985295) (lf 1135014319756378152) (lf 5301985295) (lf 5301985295)) (node (lf 7583686697) (lf 116562057658446) (lf 7583686697) (lf 7583686697)) (node (lf 15101272279) (lf 882810542271004722) (lf 15101272279) (lf 15101272279)) (node (lf 68727732019261) (lf 990910679370924114) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12282159239) (lf 1117012567442522202) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 8855392031758801862734) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 1004423676470984774) (lf 1827035) (lf 1827035)) (lf 3178761)) (node (node (lf 778267) (lf 9150593950447406153752) (lf 778267) (lf 778267)) (node (lf 15503843527) (lf 1004384090159480844) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 972868788372684812) (lf 66528037642343) (lf 66528037642343)) (lf 3195205))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 7046766631) (lf 7822347321140702724136) (lf 7046766631) (lf 7046766631)) (node (lf 133605092909203) (lf 990896932388569124) (lf 133605092909203) (lf 133605092909203)) (node (lf 16711983317) (lf 1062968270456193062) (lf 16711983317) (lf 16711983317))) (node (node (lf 10738581640) (lf 14631329882) (lf 10738581640) (lf 10738581640)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978131) (lf 122608700391480) (lf 67626206978131) (lf 67626206978131)) (lf 1007735)) (node (node (lf 972865490711134356) (lf 9297861658262689251352) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 16980091067) (lf 8855419056655101018196) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 115455096930384) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 1564815) (lf 105563585773596) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 1004413776973873164) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 972875385979420692) (lf 16040943787) (lf 16040943787)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 303139) (lf 7822284264148849655836) (lf 303139) (lf 303139)) (node (lf 15906463885) (lf 105013293023252) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 8117477200926966628372) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033287691) (lf 878297595318222876) (lf 5033287691) (lf 5033287691)) (node (lf 11342741640) (lf 123156980039726) (lf 11342741640) (lf 11342741640)) (node (lf 117112149942421) (lf 105014501179430) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 120960775323704) (lf 16577650871) (lf 16577650871))) (node (node (lf 46730922074117) (lf 963877535123947578) (lf 46730922074117) (lf 46730922074117)) (node (lf 93694038668630720082395158) (lf 9150422830154240180278) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725987057749) (lf 118760075132988) (lf 68725987057749) (lf 68725987057749)) (lf 8658067577)) (node (node (lf 1286173) (lf 7822239225953552613400) (lf 1286173) (lf 1286173)) (node (lf 106115624304800) (lf 860264503768612872) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990819) (lf 14967046248) (lf 1990819) (lf 1990819)) (lf 3260715))) (node (node (node (lf 1409392645) (lf 3211625) (lf 1409392645) (lf 1409392645)) (node (lf 1026913085091496068) (lf 9298140883638609985564) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 43435743043599) (lf 105013293416468) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 882795691481956388) (lf 7584161873) (lf 7584161873))) (node (node (lf 147336437276682) (lf 783718705078321192) (lf 147336437276682) (lf 147336437276682)) (node (lf 3154468879) (lf 123157785346106) (lf 3154468879) (lf 3154468879)) (node (lf 12618104422856248573974) (lf 1004410480452206634) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266907) (lf 118760409792580) (lf 8255266907) (lf 8255266907))) (node (node (lf 7822122132367603810436) (lf 1008922875703066708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953443865) (lf 8043744288718243676218) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709890928797) (lf 107764958167108) (lf 123709890928797) (lf 123709890928797)) (lf 17249018049)) (node (node (lf 121508719730829) (lf 8043735262827291246616) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 1004413776705437704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449944167) (lf 6936723444023752441864) (lf 7449944167) (lf 7449944167)) (lf 3211577))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 6715398561535624495238) (lf 8855220874082240544808) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 63227757764691) (lf 1004411579561197604) (lf 63227757764691) (lf 63227757764691)) (node (lf 1990867) (lf 990910676283916324) (lf 1990867) (lf 1990867))) (node (node (lf 1695887) (lf 12215148598) (lf 1695887) (lf 1695887)) (node (lf 1369155863667130408) (lf 136353267253326) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 136903762043033) (lf 105015306485810) (lf 136903762043033) (lf 136903762043033)) (lf 14020102025499227553852)) (node (node (lf 1253401) (lf 1135030264486920288) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 8855401038958056620110) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010313297) (lf 1062972120894373958) (lf 70925010313297) (lf 70925010313297)) (lf 3326217)) (node (node (lf 1319067) (lf 6420223628153316507676) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1004393985764278284) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 882782499758440460) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3342661))) (node (node (node (lf 1188972293469052932) (lf 10939990040) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3825541157) (lf 8265096200508301541416) (lf 3825541157) (lf 3825541157)) (node (lf 8929206032956583854226) (lf 1062954526426628132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2072805) (lf 846770195413827626) (lf 2072805) (lf 2072805))) (node (node (lf 5570207763) (lf 16107724912) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 136354475212896) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357961242) (lf 14965932088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105595)) (node (node (lf 1269787) (lf 8043537104443686584344) (lf 1269787) (lf 1269787)) (node (lf 139101174472861) (lf 9298167936022699835476) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 120959097602128) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 2214830105) (lf 119857237147676) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 1004418175020449804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314408036) (lf 891794094777892884) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3293521)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 8043708243428550230044) (lf 1351843) (lf 1351843)) (node (lf 15906611341) (lf 882810540257738772) (lf 15906611341) (lf 15906611341)) (node (lf 16040943791) (lf 972892978165727252) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 927848736091652124) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 102266795671606) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14564368581) (lf 1004418176765280294) (lf 14564368581) (lf 14564368581)) (node (lf 1693423836756623464) (lf 972885284268572732) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10182981044251920580612) (lf 927847087293972544) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968320663) (lf 9150449851752004452406) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861204) (lf 1004411581708681284) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034801)) (node (node (lf 51129237020685) (lf 9297978751853001097240) (lf 51129237020685) (lf 51129237020685)) (node (lf 581699) (lf 1004392885984198664) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 122610311299164) (lf 7315726437) (lf 7315726437)) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 30239724199943) (lf 100066832859176) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813078204559) (lf 860278799299035172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175186156) (lf 7305757420083579682852) (lf 16175186156) (lf 16175186156))) (node (node (lf 1155211) (lf 864783498371137576) (lf 1155211) (lf 1155211)) (node (lf 131403384971431) (lf 113262583201856) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 118760074985514) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 990910678431400004) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838675991) (lf 981902377450422358) (lf 5838675991) (lf 5838675991)) (node (lf 11511308769138242404392) (lf 8043708263219759530048) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980353181) (lf 1062972120760156228) (lf 16980353181) (lf 16980353181)) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 8043744270026546003992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1004418174752014344) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 74773770469384) (lf 7449927751) (lf 7449927751)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3391869) (lf 4764917767) (lf 4764917767)) (node (lf 8486322024707295297670) (lf 9150404808059149271080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 90166329475108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712098005) (lf 882796790993584166) (lf 16712098005) (lf 16712098005))) (node (node (lf 13892706439) (lf 13087752250) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 131955623329876) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564368537) (lf 990896933328093234) (lf 14564368537) (lf 14564368537)) (lf 16980599021)) (node (node (lf 31337759285257) (lf 6715317487938654404632) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 8855419053356566134862) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 118760813355082) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293453)) (node (node (lf 1826977) (lf 7822176177757792567324) (lf 1826977) (lf 1826977)) (node (lf 14564253833) (lf 105012756152332) (lf 14564253833) (lf 14564253833)) (node (lf 8255283307) (lf 972867689397911572) (lf 8255283307) (lf 8255283307)) (lf 3260743))) (node (node (node (lf 11342520453) (lf 878304192119652376) (lf 11342520453) (lf 11342520453)) (node (lf 57728185999397) (lf 8265105207707556298792) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 860285396503117862) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147479) (lf 1062968270724628522) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (node (lf 1466533) (lf 138555109113976) (lf 1466533) (lf 1466533)) (node (lf 9224371956933029675210) (lf 14967046200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105535)) (node (node (lf 6107144219) (lf 100065759117336) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 9298140915524447191126) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 6980100176) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 6509830169) (lf 138548935098396) (lf 6509830169) (lf 6509830169)) (node (lf 15772278987) (lf 105012756545548) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517284) (lf 990873288056438804) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293523)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 8043735265026314502172) (lf 1351717) (lf 1351717)) (node (lf 129757137682572) (lf 105013293219860) (lf 129757137682572) (lf 129757137682572)) (node (lf 8855513644349823500462) (lf 1062930883168501780) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 129205167055019) (lf 117659958689846) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295802005) (lf 1004423674323501094) (lf 14295802005) (lf 14295802005)) (node (lf 16712130777) (lf 909830485801779260) (lf 16712130777) (lf 16712130777))) (node (node (lf 10537312403) (lf 954876383787122766) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974220062870) (lf 9150539923744552026166) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 107758515519556) (lf 15101305051) (lf 15101305051)) (lf 8657969217)) (node (node (lf 85837127663781805736280084) (lf 8265006119719660945432) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 1004400582565707784) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 129749620686943) (lf 7315693605) (lf 7315693605)) (lf 3227955))) (node (node (node (lf 11074084997) (lf 3285391) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 116559507521576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998018190) (lf 1004400584444756004) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 846766896878944292) (lf 1990771) (lf 1990771))) (node (node (lf 1286285) (lf 981891932425502760) (lf 1286285) (lf 1286285)) (node (lf 1071961176664260750) (lf 123158187999296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798002144061472918) (lf 122606955855914) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 1062958370959196230) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 1080981571400237142) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 9298167925027583557696) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 108858027147334) (lf 778331) (lf 778331)) (lf 3252619)) (node (node (lf 270359) (lf 8265123213309972791320) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 122604674154504) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 118756383457288) (lf 16577781959) (lf 16577781959)) (lf 3506497))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 7896071247040891846696) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092925651) (lf 118758262169636) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990869) (lf 972880884745601062) (lf 1990869) (lf 1990869))) (node (node (lf 87970460827784) (lf 13826023502) (lf 87970460827784) (lf 87970460827784)) (node (lf 11289920815357025861650) (lf 131955757547606) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711884953) (lf 1062954527366152242) (lf 16711884953) (lf 16711884953)) (lf 16980484285)) (node (node (lf 10330428900450345582600) (lf 7822122132363240767512) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311901) (lf 8265105231896812109908) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 122609103339594) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293461)) (node (node (lf 1826971) (lf 8855193845887406506012) (lf 1826971) (lf 1826971)) (node (lf 13289160840) (lf 1004410478438940684) (lf 13289160840) (lf 13289160840)) (node (lf 7181262891) (lf 8707610881700160389140) (lf 7181262891) (lf 7181262891)) (lf 3195211))) (node (node (node (lf 1384585) (lf 963877532842246168) (lf 1384585) (lf 1384585)) (node (lf 7046766601) (lf 9298167911833444024360) (lf 7046766601) (lf 7046766601)) (node (lf 1531274456545771540) (lf 860290894061338662) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130803) (lf 118759202029618) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 927848737299611694) (lf 12013756563) (lf 12013756563)) (node (lf 1548437) (lf 8264961095818015064110) (lf 1548437) (lf 1548437)) (node (lf 9224371956382669815962) (lf 14966128696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 10537361547) (lf 116558433779736) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 8855446081551400173658) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 129757338239056) (lf 1925351) (lf 1925351)) (lf 3227941)) (node (node (lf 12953329821) (lf 6863008536317934354460) (lf 12953329821) (lf 12953329821)) (node (lf 129207314800843) (lf 860277698713649172) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 7453331363877431509012) (lf 16980517101) (lf 16980517101)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p27180 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152c21c443f8a9610fa18dc38306350c7e1c1831e86430e0c1904469874611a21aac38106a90d3e1c0834e869b0e041a6425584320952128c21904a1095e10c8256854f086c1534471874611c2235c3a308d5093e10c824e8983152426044bf8a9212fa25ec54909790c661c18318863b0e0c18e42f1843a0bc2154c21b05510f461cf83d088df0e8c23744b98a9212e225dc54909750e3e1bf838e8abf15142af44ff8a8e13fa27dc54709f513e62a384f889fb151c27e455d8a8a15722adc5450ab515862a285609f6b0e7c7da4f898b4a3d3a7bdc3a31f11295e10d8f7a8b23164452b436f83fe0dba786c5491e193c5e1c18f169fa7184c31d4fd185ba3d6408c4fcf81ce3f3602f82528edb14f42aa881910b21db41bc81751e16068406080a901bd3f2e0ad8fc990361d9e4258766857f093c12a85bd057d3f1e01b83ac9f8b04647e1cf6907593f0607789a0900b208440247a990961ea27dfc0cd1f7b080c0734fbb81da26827dcc1ff07213ede02f80d104a53ed603285c307a1034606a80d100490eb61ca83ac9f67160c00e82529f6314f439085549f5f1c84288810d12da3d247d3446d874611b27d6c385019a3c027d5c217007e3e2c7d4c575045d3e9e0f8835902ea067a0dfc7190a823e8c22688091016218442c8817100215540df84ac9f4b1c64288896d03e6208c0cf87718f861dc27d1c17b0d6211342774fa18406058a7cfc6b9069d156629e85589f3b183c306859294c307cc2888a5f8a7a1c642aa8697131b206c424c84b109125b629e81f30a2215524b5c98d14be25b4193896a94bf0ccc1968a50931b0cd41958331131916ae52e8a5f089a2982023c5ab008d3e6e07487c493430e5401b81171ed20eb2236c65308d925ce4d089729f3329944fa4f978a921a2c1e584be9f2b081c26d816688db040c2364a6595860d645594a578b06007412a435187020d424d0c9a1065e0c9452b49a194ca0ca458b499583ae07940b14973932a25cc19189a09f2703e42374f918b823e2a7c7ce4d08ea390a7c6c5490a8a13827c5c05b04a93e262a3854908d117062e085bd0e150b7610a82dc9f0f07ec0b14f858d720d427c1c3a308d93e062d9804f0ba201b4419874d902a1d327bfc20302d50d4e1c083529efb0e0435c83529ef717ac05282a685830e141604f7986fe07fc1c74f778b3217427bac2bd1ee7186c30b859287530e541d443938e6a0e4a7b8c59907593dbe38886d09edb050425e4f6b80660eba14dc213012a0a6a1d7c59d075d1e2e2ce85db072a084c044803305361e2c1d747cd902a1f323afc8150ebd3da63e787618f6e1d82023c047045d3b662e18ed89ecf1cd42b04f658e6a08341c84f63819a03921b7c36f1ec31ca41c84f5f8e2a0e327aec20907213d6e1ca859d07553d66074875a9eaf0e7c2a5854907a11e6e1058f4482db1cd40b64563812a0a62074c8510f35038e07481d301c505b62a2820d0ac505a60b481d102d93d56081847086230dec1884069805a0eac0348f538e921f1a7a8c02d07550bbe0128edb05de0c727a7c043045d3d362a48149004a05f40f5479190c21e427a5c1d503ce03827a4c8190d6b21643b646b38d6a1acc2c94f4784123d1606680e6845f085c11742538432094a76cc2191db13d0e1bf872f07253d061bf83929e7f1adc29586e29e7b05dc278443d8a96036421e4f3b8f7e207e410881e837701040798024837306e40e781ba9e5315cc79485f6844f166c1134f39844a3cde0358f358efa1d2642987488e871d0c74845f18c5217c2799c20f0ef6089a798c83b0efd3cbe3ff88610ec53cb601380ac9e571ce43e24f29906e21444124f278e7e1dfa111c20f04453c961398e309e27083c7894f238c4e3c862ec85f28453083c1144f1f8bb617ca78ec6291d253c6e3e4883b908a20ea78ac6290b9d1d0e2ca85a90b4e38c4741839500723c543c187430f9a0eaa78ac5a91c62169c74180390b2a3c623c5cf150f153c6613982249e2f1a3c0a5831c8fbb1f7478ac8510f891cfe39f883b1e213c4e01882289e2318a42f94f0f81de0462786c68f029612f2785c1f3039a15543b98861102d3c263c0875d907e1d723bac4f1039a202c42c87749e0f04dc33b815d0d363c163b4882110993c0e2f2859300420a9a780c61305813bfe1bd81350cf20c4c34d87a710c2211a31ec6b709f517e62a285628beb17e42b385f48c6f18dc379863c9dfb17642fb4efb8ada1742079c0f501e607aa21ec61d08793be61c282be9dd700240018eea9def152c21e47d9902a1f623e8c8510fb91ce639c87d09deb001c00085b5047d3bce3e8885110593bc6428878a9ddf1f4c3ef47f5800e000c2ed82988e831d043fa4eed80120004417c5b307811cf639e882e8f431d043d047d38e7a1f4a775c5d907e13ba63f088450fe51e263c488530f393b9e2fb8ee58fba214441b4ee390a61e2215dc38505751f8e3a187e29dc31c5c34c478790a21e1a3c6c79f108a1e3276fc7130e3a17ba76ec5b50ba105260a2814900493b6e0a38143004904ee09e813b00490e461bf83909db3019412a40778a8e0fd421e407180e201dc0124e958c5e18b474a4ed78dea1bcc1cf83a108813b5610c801d0b06095a769c1d303b606da112c20f04493b4637b86ef03020d42755c62d0c5e3aaa767c1f90719) (q (ReplayFast.packedGroup 6 0x7dc0ae50b98cee1a6285bc135026e2a7a85ac13521671c64819c1f7206542c677c86f31e8142be1b68f60a15b06041b281b09edf1aa42848f6e8a5f0804268852f0ab942ae1c0818103d542a60c0835287f70fec27e50a78dde18ea4e5c9cb0a0a270a832c2a50c2a4192852c0bf01c5036630e80d9087d421e09c9086a143026485050a380fe039a850c5e50549427e152809d0132039284ec1811f09426e0b0828a90bb0ff40c6885d06a5035606a824b058142660268240a113187484450978bd20a9a84ac2bb053a3b6a849c2eb01a11fa63f4881c824305f409081b2a123143c0fb9010a11f052c25f5011a0223f5a846c3a3074213e2845c4d702cd422606c82c0a10f19f41884f91887a295c7c843fd87fa062c27e50858a5a13442ae508387ea1bbc37984fd2103076c77b507f8b320eaa83ec7710da141ee0a08ecea0f30de43d98745068604c416a831ca0ef076c27e50758e7a15ca838c243057a0aec3809070a0e7090c160907183c20c7a7c8c0d91f2141be05687590f9d3f7e7ef83aaa0db1f3c1d5506b8e7a1f1a834c06720a93b4e0dc8ed3036e41a4070504184024102834c03d00e6415a7b3cf671fad419e0ed80e6a0cb17ac77b4ff38d6e3fca1e4c3c90875057e0f9810d02be25b242ec2a5054217ac42e5063878a0f6a830c80b1031417e81183aca0bb019c1ef505b84960bac01250598e663d727a6c0bb1e990d160ba8344a0af05f40bf8024a0ab08c4146434586ba0d12829c13502b93d861048f60a0a315640afcfc902bd413e343870aa09b182c218504b8ba2412639e877ca08f1efc40f8558a08b05d41ac81a0a087144c3898556868b1aac1a250418e62158281fc5e5054540f63988f50a0771ccc31d5039907e1eea81bc3b107c940d605f9008a06715647e4815c90731cf441c50318e4e14c47ee502f85760b0430b82a6a05b019c073502b8bfe18da814c5a1204f00e4812c3a7044a408e3c287cea04301ec101900f203f07840b1501d871a3f6c0ae501b9db60c7a80cc0c70865405e36184fea02b01fc7a35013827212ba808c819107e1b42807c07b0406037a806c13f0639402e06580e690bb063427e47718ee22172804c07f01c5401e06780e6a00b074c0f08164a00701f47de500180b6094a7ffc6050c713ff609b815c9ff7060c27e4ff983b603827fbc1770a1a1aa42784ff587ae039a7f9c3f509f93fc67ea8f310bed3fa605f81fd1fd13fbe05f80e49ea308047a84fed878a10ea7f5c10d033d3fa606780e49fcf033477c4fe59e9206827f1c17703413f860668fa29fb31c847ec4fdf8e6e1f127eec20b0ac11d9635a87649fb71da43df4fd9865e1f0a7dbc1770d5211342774fa38c263be27c8c61d1df13dd63a087ca9ee307840b54f67907e20621c9c37f07253d7e26d82070bf13d4629985609e7b209c40b41ff83fe3d02785c2051e813c0e0e6882a9dff184421f4ecf878a12fa4b9c6a9102925ae38988698a263f5a3dac7b51045219e05480e28edb07cc3b642ef87060bba432c53d1e150afe10c82be837f19dc0df4863870a3dd2430c2191f2101a61ca806890b308647db45558e32155242bc21b1e05214e1968efe90a314fc7d1484b805a3dc2422c96b12e5210e2a28f66905f0ddc7af43af872a0eba410c3951ea1158e2ef8562902b14fc79e480d872e20ba113c20f044d0b6610a82d88443083c110429784260a5a14cc2130531155e29e8556877f0e5c1df43c3872e0f0a189c37b062509061088240847b084411e423f842208fa1f8c39907e10c561bd8314861f0dec18742b386fa0aca14ac21305290b7e10a82de85b7085416d47c386ee3b3a1c6c37707190eae1ca83aa874f0e541d344578736115a1e0c3970781116e1cd845a88ab0e6c22a44f18a7e13c2218c54308611dce3e187728f831f0c3e047b58f861ed23d6c7c30f59073641081cc8edf20843b747eb90421faa3dbc82110191da6410876880231edc00847998f6e1e623c2c7b70f091d663db87588e9f1edc3a747a58f6e1e923f7c8150fdd1d5e40a87568fef20543fb4841908621023f4c8430fd11ff642587fc9007212c401483f90b2215a405c85910151fee42c87fa904f2184413474590c21d12404c86110111ffe43087fe8fcf21843f347b390c21eca3d3c8610f4d204e41f88128f6320fc3d84811908a20423f0c8450fc11e5642287948ea721143a947ed90a61fb23d7c8530f5d209642888248e6f214439b47f190a21fc2376c8690dd9217e43186ec9057219c376482990ca1bb2413c85f0dd915ce4138572904b20942b94779905615ca3bbc8290ae507363bb81cc8ee71de40e647458ee60732008c74500211cee39d80108e6f1cdc008434386f20d0a1a2c379068913be29f84ee8953150425444ad8a8212b2255c541095512be2a084ae886b150c21a44338a8610ca1f7c39907dd0fce1cc83f287db0e641f64459873611627ebc53d0aa9154629e85508aa714f42a94fb183f23ec27d5c2831f553e7e1c08f9e8c7b151c31e4393841a0e4a7c5c2191f153db62a48f6c9f0b0e047c24f9387463e4a14dc5df05353d8e1048f629eab194c7aa4fd58b3e3c4a780c3851e010af61c282bc85870e1416144418a961102150c21b05410a9610d82a48547086c15144f78a8e13da201c3a1080510ee2a5843a8873) (ReplayFast.packedGroup 6 0x17648b2516d8c5a35d25e8cbd11ade2f928b5c5971e2945a65cc8c73196235bc056808b1a71459e5e68b98a2cb165c2d986270b9e20e641c85f2a2c72e648a28f4a9f53079c0ea80e4901b0e041c28b99070609442bf824f00320aa489c8fa9187601246358c73189a312487c8f4b0812105462a8c5118de17642128095101a458677783f0a2bf1d5c8884fa99f522e6289cc3a51732457c8a2914318d60eac3e3873d228a44e28afcb99074a457663983dea2b703bc08b51598f0a08928abcc3b1ade31428aac039005a2e528a9c3810706194417851519ea60eb28a7ccad1ade34628a6c02d075a3d4c03547d98fb21dda8a5c281005a1f3c3e3874f0e7a01b41968f76a2930cb48a3c33315313ea61c18385049e004c1c183851f5209425e6c38107060e141518bcd0541451614190f8a287450c2cd85991891450e69785a118d545060cc8118a27f0e041c180f705e144f609b90b922773c140ad513998e631342d990f904b2173c3178c54a26b11e423d8c5b18ce193c899c5a30dba19ca896c4f308d1448601c9121044944a6027806ca1c300d40ab827521c1449e327912381f212447c151218efa445639e9100a1ff013c0ab806ca09702641544f33811202b2784cc7307060e142d685b304ae016c5d44ee78f061f344104d6f87020e14652c5eb014a0aa2650c02b044d327682485ce991f176c4124c8b8bbe0fc2643c7371e65307e6b78197183d320e12b858105e131fe2cd904b044d31de2a180c7039931ce1c18385186f170c0328256980700d40ab8f08979b15fc00c8256973332846419115186e31dc0188bcd082a32942cf8c7318063b9c6508c83222a30dc63b8031179a10546528c730812322c0158b990006323c1f8842507aa321a63bcca1190631dc6528415080e2f34645808b223e448263bcca11906445461b9123179a10246458c030b3e08a47988efc980743fc64e8c7718fe300a891cc73222a30dc2cf90ff193a31dc6018fd50efe20ec2fb8c7f8d9631fa64ac0390b42325263fc2ff18fd43fe88a8c371942320c2088405082632946458bcd21fb00c47ea8efb8116447a650d115186e32662d080392259325682f822898f716cc1df4c77a266448c88a8c37006a041c0f186ff0dee07540ee8c7718f6327423d8c8319320f6489a87830ebe04440cb85110a162f34204816309fa15844df4c7b98f616542d38c83224e1e0c3e69115186e00d41d54c7b98f63264893877d0e7a31dc8998473020e445461b8efb190611e464a864f221e0c0c370867319421a4413b90ff222a30dc63d8ca104ee00d487e8b989df7326489387830eae104c1ec8bcd17321014645808b1e5931de8998107222a31ec0ab8b9919320f64641847b08f2327464a8c77221e0c0a63bd12906660cbc8919115186e449c3bd877d01d21cf46508c770b363bea63bd12905ea31ec63b832505b9449e88a8c37006a449c1145137835e0dca899d123222a30dc01a9133173244d43c1875f022e055c63d51359732445461b827121d544ce88a8c37006a44cc64185a1226a1e0c1145135a22a30dc2d080350f9a0eb2899c3d9193144c60d7838106fe44be3708372a25b4424114512b86ba2aaa3d5c7ab0ed2056a894cc7b222a30dc650827706fe28ec88a8286a24f1684641859f08223292892c64f0ce5448e07780ed192a31dc887c3810706040c32982f098e7176c8878c72a243445461b822104de31ea88fc7530159445663d911505fa0e2463f511d8b5208ba88ad11d220e31cc1c0837f15560bdc17e911518ed441e1c08385220d447617e8bcd18f60e040ea81dd07060dfc63f8301180606c40ca89e313ca279c193835b1f3219944fb511b95860c94553511987020e1481f511786762ad288ac33b18fd444e2cb8f10a2230224058510f87020e142ea85d90552029464547538ea61dfa886d1090449442e11391098f061f341d5510781320a82882c19702313c2608b8f09044d440e01a81171e120892880c5b31eed43fe1eb8f770b66321a87ec7830e9a01ba87dc64f1f2543e61c1838521ef016c12750f586f21aac41350f38f4e1ee2878c7c10dd943be10d8219057943b623384c08da71aac36950eb806a0882874c7311fb9439e0e98ef68d3b263434e504d818e4132872c03f0049027e04f80970839438e05f81fd036d0816102838ea1c301b479acf350449437e026802d00da3d4c1d450dd8762135c1f250db876e0f7a86cc18d0d8613ea808c7132021210e06480cb00490d0e0ba86ab068508361068842a1af082c2fc50d58cfa04e418950d384123d0a858c35d1561035610480cd01aa42c2868c5130341433e09b867709593d1e221897c9b4f144c53947ad8f5a09fc1388e328f5b36dc1398da68b23156486287ad1045035610480cd1ec602647a382b70436164406a8f41071e1bc41b082a70b1202f4865cedb004a0b8c18e4f4785821bcc1c88361205d164680a8f630132086c066820921960e4437786f3058216447a3803b00b63e2c012857f054e06141738350a19b121426050cba02a3d8c04c80cd06c240bc153857f1f163d1a0ddc099043606ea864c50d0a162dba863c1f302ee141c7f2cfe51fad42d619690b4a18b0cb409a86790625430e8608aeb0a0e27da860c5050a2627ba85fc26f04fa394285ec14b0981259e2828966a177))) (q (ReplayFast.packedGroup 6 0xeb43e787850072089412d800697cb00e48864bc181d6454a5d8c2f11a5d2ea6003838506fe0ab41c48a88974b0e041c2904a97330974812480d8072001c130905f044d0bc61788039000e0984885456788f20eb2178c00704c2088c3be873d05e111a61c48a6285e3001c2da8261189909461c083850bca412a003cd49101a11a400382510b362e641c1838505e22ea46bd8ccf04461dec3c187390eae1f342b38ba51762016c12b8581227e2f041d58d1c978310542088be9183e44425d2c80d175235ec00382510b362e64111877b0e72159c3c1874d17492ea6178880d000e09442cd8ba9178200ac5f24b9d8f061d345ce4bc1901a001c128859b196200d45e0856717ee1f6a5e0c46917320e0c1c28cdf178230cc02d913f0b02095a658c251101a0bc45d480070b3634e41124ba9800e09442cd8b9918e63534111877b0f061df439c87570f9a1cf42b38ba91e122fea5d4c00704a2166c5cc8c731982345420a8f3317c10bc6406800704a2166c5cc8c7305e200ac11287830e9a1d5c3e68cc1173a353468a841522d22f825d2cc731a7a2e76027806a85e311a45cc838107060e141788b9d1aa2333c5d88ba519652e761788469173231cc1c08383070a332c5d48ba519610bc62348b9907020e0c1c2857f0b0e095c00d805b05e22e726a8c00704a2166c1118d398efa1cf45e64c83803e0bc25d2c2a900b6007c641480d800e09442cd8b9918e635245d28d6f101a34e42ed8d51196134e61288627000e166c6b0480d9a922e946b78cb30bb620325d2c00704a2166c5cc8c73174a34f469c86270bb235861118d5d9e6217ca5d2c00704a2166c5d28d519a3220d45fbc78504452e966a885d9101b0944003859b1e4e088a234c00704a2166c1078b9918e6078c37f81dd0e0a20345d28fa90812104c27e8d5d072e16cc6a482250ef61dfc3be883b0e7a2fdc68c8d510bb23bf441286c50c7e19246b285a7091a11a433984cb097d2fde003880d04a2166c6a482250efa1cf46ae8ba51f5210545fb4d5d974a3ea42048415101a001c128859b173231cc6a68d3d1a72189c2ec85f3107a1e14112825904f243e45d44d4984a209cc0034d358e7a3c5268cc5b3197b189c2e74bf79af62f362d98bfa974b203400382510b362e646398bcd1a2a16cc5fb8ba521f20964112877d0e7a313668e8bfb8c5e173a5fbc251173231cc68a80070b3609e45f2c04f1e712f463a6806a979b203400382510b363c6400382510b3644225d6c279044d2036003802b006200e4128859b173220342b387db0f0a088c12c827721f22f5c20a8ba48acf2e64128800700563c240188039000231cc5d68d1517ba103c68c85671a392eb65cc8251000e00ac7848031000231cc20a840717c22fa42b38be4901b2e6412880070b362eb487c8259101a088a5d6c007005600c401c8251173231cc5d28b8f17522f042048bb100122eb2406c007006200e4128877f10762f344068bd117f52f3600382510b3634d478885db0bb2453a406c77d0e7a1dec39c8251000e09cc5cc802b1e12166c2048f1517320944003802b1e1200046398d4d1af635842b3c425078109460038b9904a243e412c85671b3a167c40682230efe20ec8b685f28acf159c0038039006234bc20a8bf68acf2e6412890f904b2001c11087830ace1f345fb8bcd082a3baa2b3d167197a02240038031223d09465cc8c730ace09446ce8bbd882a0f7a128cbbd0ace2f341288d2f19821f3c3c2800700563132128c80d0ace2f345cc8c731a922ef40278007005610246ba8d5d084a459c65e809507e2001c5cc8383070a1f943ef87850fa608941e082590b5a09425e6c007043e450c2cf84151b39159e5de8bf7179a367477685671ddd3bb65fb8bcd1b3a001c5de802b1dda17547968cbd0bbe35742038d2f0452408c6604f2d800e00ac1c083850552020c138911f04493bbe5cc8c731a92013c003821f0aca450c2038d751aba1094045916107813bb65e68d9d17ee001c5de802b04522e646398d490ef61e0c3e887cd198234bc2038d751aba109404583f09983001c01583aa979b2fdc5de8bcd1aba022c66087830eae3cb2775c3ab1a5d33067ea8006979b001c5fb859f177a00ac6b78cbd179a31361388224979b022488f480d8bb6176465e8d6f1ab9001e5cc880d000e2f346358bf7228a009c5de4bcd979a2e646609145189a176c2ec9156989b2e646609145179a43e46398c4d04b2459462a4bd1a226176c2ec8bd099833d2c003c00722e100262128eeb1dde3bb2003cbcd101a000c5cc8c7307060e1487c805b228a096412b8c6b189a16b40038c490812315462885d9084a45ac1f887e11061001e5cc914521f22f3463586290b2e0e0c1c2805b04ae16b42c08c73189a096440680090002001c01b8bff0b9e20b4419873d0e721f341e183a70946448c62d844f08ea15cc63385d9081a31425e6c80d173231cc5e68c6b189a31bc2d98fa922de103c8aa859918a2315487c842504b23bb43178739105a173a5e6d16300062e646399139081210546bd8d611b3a35342128eed0faa1f841f885df179a330289ccb99228a4572406d1391f5220348b78b99228a45c60f381d501cd45be624841518dd20365cc81e703aa20348a280e6901b3ea4406825922722e646398c6b189a31242048c5518a2) (q (ReplayFast.packedGroup 6 0x269c2a289b913762f5e2218d7897832f045f94bd38a92151c5f44bc1978200e401b8bcb178b0c045e34bc197f22f5c5e28bdb0b322f4c1d687cf0f8e1d843c2873d044a2f045e5869106020bdc5e38bd501da268408c814f03323e342498bf497a72fe42cc8473180e2f1c5e98f8d0d222f04180883522b22f2a5e9cc07178e2f4c605c3011795301e239847917de2ffe3278f7a97a711cc2a4821f044a1e0c3a68bd3178e0c0c23c846d17dd2fa607c846a97c31d8408c4bdd87463d525e2cbc517af09f45ec4bc5978a16641d587cf0f0a0bf41128bca97932f245f14bd38a92152c0a78161172244a40368be3009a2f267da8bce978b00e401b8bcb05f62f1a5e0c5990a92152c8808be31f6a3b745e746d58e261b525d2ca251733141450f499986be0d744cc46478c8e1aac16f4b958432085c1434b8f8a7a143c2aa898d931a1a624b3c3671f0925864b0896712c52cc683585ce964309fc78a4b1f839e3fe258ec339054d1fde52687f70f452c5e35b84f69623165c68c8b0fa0920892581c5b5009a08fa4ffc08b13fd2bf62d9804f078127fe2ec83f08f131d8408b40a3814602941a9475b8d1e42f22b4c3d100ba0f920d7c0f105be1e2411440758ad206bc03a85a1007211cc5f445f1871a27e434c456980ea0bc42b48006835f01d41788007035e15a66638bdd182e441c01a80ed195a17c43ad82ad0ad1203616e878981d21dea3adc00704c234ba2b4c75b0ef608942b4856505ba1e2411e475b8f0e03a457e45f185e2331c003830719c90b5e3ad8cac835f27fc03a82f1000e00e42d081af17a62f140768bd7060e0974112877b0f0e03a416e856d0482013402c8b8f17c20f5c5f842938e8a1ee20d7c38106fe0a4c0d78c0b08f60b5c66b41af852620340d785f108f630ba2f8c293101a06bc8988d94835f06bc00385b504c2168401c8c0f060e08943bd8787160506be00382610b4200e423d82250ef61e1c2f881af000e16d45858cf88be3001c13085a1007208943bf883b07020dfc1b986c50dc21b7c6cc85db0be12c2e1838b03855a08f2406d10707020dfc603847b19720b5e0d7912e85270a4c8838ca91956001c1c1830715390a4e1498cdb0b422032149cb03000e0e041c28aad15160b5c14985a100720e541088233046e321a581c383153929360788a4c94a3168401c8228949b192422c4563855a158a505cc77105527fe1788302852f0ab414b49fb8b4200e41d549f98f82213a4c7cb311666141c50547af85be1e943bc479f855a27e23adc2ad000d09461af8ab480eb0bc46248075188106a6108808d00a2004203acbc90eb601d4128838106fe06a45ff847b183d06a61c0837f03520dca03ac79f08e630f4003830707020e0c1bf8c4506061ebc62d83a301f2193c2378075131e30ea03ac041000e08c437f81dd07060dfc10d8d6f013213f401281ab04c60e240978a5100ea0a123d7c007060e192407882dd0f3a1ebc1318389066d09463cf8c3d000e0c1c1c0838306fe27ec622830304a2199462d8b0f162e11d41ac8c6703562812128cc45187a0e041c183030cca2c3c581833b04a230ea4fdc2ff0cca29323cfc691149a27ec61e8007060e31bc2398b0318b61924078847505ba319c3cf81ab10762c2c17f8c4513fe0cec61d8ba50aee2c262c3867293ff0e041c1837f16122c441af89fe96171674362910718762c162ed85f6960731bc23986ff0dee077407c864f08de2c0c63384fd1ade30ec5828b0785fe1b8a582c38107060bfc62286cb06762c42581c64f01f211bc63783810e121bdc1c182ff188a149c62a86730aee2e9463586331876189c19d8b0c949b11cc5ff847908f6316c6338a4d0dc20c0a526c64f187a001c183823107060e14339857718d62e941358c3b050e0ab452649fb8d2211cc4fd913517fd27ee61e82511876001c183838107060dfc17f8c45131f0cec1c48b088eb730f4003830717921d6c2b4859d18de094461d898f13f62c145ff8b0318b603c46194b0581da00dc08b8f5905b927ee003830707060dfc8a3498f84a230ec1c0837f131e0cec62286df06e60bfc0c78bff01da00dc7e8498f87020e0c587866b16151d6e61e8007060e0e041c1837f0eb62ffc4c789fb16262c2c1998b1f05fe1994622835b164127ee61e875b17fe001c183849118b603c4582498f97fe001c18389fb000a00340788c5b000e2c1c4c78b9504d20eb47a9806c960f121c63049fb97fe001c18389fb160b124462d864905ba3e6c1d3498f8706263c0b08c6093f70e041c1837f13f52c0e1c0838306fe12444fdcb13131e2c2c17f8125188a0d64500475b979230f401b80ed000e0c1c13189fb031e0464883875b18761e1c07482ad15fb08f42b682dc93f7315461e8107000e0c1c1c087090dee0e0c1bf8afd18de18e431689fb16392bf661e8107000e0c1c1c08383070a0dfc1288c3b055a2bf44fdc3030ce20dca178d10f05e22e6417b8c491792316c17c82f517fe31046228bc108f2441c61d8c4d000e0e041c2837f055a0e245818b0513f60d743388b06989b2ffc01b818f1f8930ce20b840f18ce314404a85df09ca116477483f2983f44dc6334bf782ae26825d8cba919c92e661788b990b320bdc6354b9985ee3122178c21f22862ec417c82f1185e443c6c284790072001c5cc8cfc97d3) (ReplayFast.packedGroup 6 0x34cc2ce81131abe17641cc85490a9600b441087c50fa20fc42128d4b1f6a328c108804d0e6d312613a84a70226357c2a583e90c5a2d1a13ac4a717ae34cc2ce81131abe17642178069185e33fc6188bd31b0e11346c78161177e00b441082750f8a1f3c3e8874f07e6002c03649c78a96151c5a1854516ca1c1c37a8d790c66271a60fc48d17fd2f5e2178d8f07b226541ec8bbf094e33fc1e98d4b04ea303c2cf802b1e6a44a213ac275181d129e253842f09ae363a5b3c0ed022d129e2538c1e938f110c5b344a7894e2fe46d084171b2e363c6d084a717f2044c6af84e5138e11d420a8d32938f044c6af81e903ae151c2a58b431af210947fa8d4a894f36840898d5f094e365c5eb8d330066271c5ff8d8709ca270423a8c3117fe361c1d487c50fe20be45268cdc938f2f5c6998033094e365c2a4854708e631246c383a31eaa124466e8c3101da271a624c42f094e2f5c094844b085e135c2504bd797ae125c6c74bd7894e365c05481131abe10bc0f481d717fe361c4e08c311b1e058407049c18152075c0ef8547020e065c0d984e508ee287a253c4a717ae30c401786dd189211cc2448d8701de270408b4c49805e15142a38539185e063c4e0811a97af1b745eb842e97b704a421744a7882234ca247c12917a5044e2a485470a96129c6c3811318622f4c24780f9090e11c42c08587080600647ab83da822715242a384a71b0e152c0898da10bc6100c00f8b078c9e11c2089cb0717f200bc6208cbf011215242a383a1094e361c7aa8cdd01da2f6c69984051b2e065c05887550eba044c622c47317fd2f6e5838bf9005e15242a383a1094e361c7aa8cdd01da152c1ca8c450806007c5ed846a988b0e545838bf9005e15242a383a1094e361c7aa8cdd01da161c7bd8bdb88e61e247b54b078a92151c1d084a71b0e3d5466e80ed081e368420684091b2e34cc23d859d1341129e2538bf9081e368420684091b2e34cc2ce8475160e3f046184b07894e2fe42048d8f081a365c6998475081e1bd421786fd09ae2c1c6d0812513961b2c17f8d12939715142a38a2516d6141c5b744a7894e30c418089ca97af12745eb49cb939631b25ebc5450a8e2f5a4e5c031139636842cf8c41197e02242ed8bdb0ea21d643ab8ef1107a1e0c14c85f3058e0892620c5470a96305e05285eb08052f6e0188f3294eb1b8429c49cb8a8e152c2f184070816100c6998d97010600cc23a906f0751129e077802f094e3684203840b1a66365c23c89c7832e044c4e0c75d132f1f2c1d444a7894e363c4cb8d330152266e0f481d707b203824cbc02f01de0e6c23c8c3b1ed5129e083842f03ca15140eb8547031e065c0ca8d971a261b8429c849302cd10be4cb8d8f0926266a216c4a7094a10bc2168f029337363c0f481d71336271c6af89c11a960f5c07049c780d22ffc6c389a5132e1c1c37a85450a8e102c6bc8633136211344d5c9ab137d27060348bff1b0e26944d9c4251af126962a3854b135211344d2499b97fe361c2a28547132e266c3628539082606ac4d98d3308f230c24d9c9970e0e1bd420b8d790c6626c24d5c4431381266e4e38da1132e1c1c37a854b133630c44e58d790c6626c46178d33080a357c4d9862d135526ce2128d4b07a6363a4d8c5450a9626c44d284431365272e5b089969393030c0628736938b212434d499b932e266c4dac4951b1d266e034854717a6361c4cd89c5089a26d24cdc6650a8a15244cd49c7932e105c4e1c1e903ae0392367d0390d9d257e2a2854712bd26be2a4854717b9268e12f90de932f365c2a28547132e268c4b0c961135e26fc28989c4935f141c28689c8934715142a486711345257e4d789b10a0e257a4cbccff1b2e1bf40f286f50a8a15240eb81df0e06265c6898391036a04b417c831d06a2264c4d1c665133713846c749938a8e264c4ce899b06b627124cbc1e50a8a1c0c2a3837105ea0dac18e8993137e26444ce89c5064e143c4e1866b135d264e2a28547132e27244cf89930a120c9c4d8866b138d265e28285031346265c4da83270cd6272a4dec9830a0a262a034c5450a92151c0348a75136e26e45ed8d970a0a19c44de4bdb80d22d862498d8e8f131e243e74a7580d204a40f281d7211526b60408a7480d31c1c37a85450a92151c4d68b611b2e2f6c60b8b7118822f4c6c384e508ea357c69984070c6601a2620c1e503ae30c40b3899508f60f646994c179b2e15242a385030a22289c05f85491b2e140c2a38511144e075c0ef812503652f6e2a285490a8e26dc28189b896c32d845ed4c0f860231b25b0c9ad16c234cc6178c310e0e1bd42a2854700d218cc2ff8bd7824a14e2034c5450a92305c0348adc96c31c1c37a8413082235e43198c17137715142a4854b134e26e422189ba935b15244d68b611b2e15242a38b5d0a8a2d7c2838a1d03d2075c05f8c0e96c315242a28b5f0a962d046208bd716c1310638381e90dea075c3198417181d30f62ff863498773da40894c338e0e1bd431a4c2f88f2307e5ff8d86982f07a40eb8c0f80fa0382034cd790a92152c6078d97082e104c6d08d330b3a01f41ef8fb5177e328c0268068981f301c2a485031b1e303c26b8b60981f15242a5844309ae2d02603c5450a92151c2a58b7116e6110c5a54be98e0e1bd431d4bdb8e0e1bd431d854b0a92)))) (q (q (ReplayFast.packedGroup 6 0x11642b783ec801f09d469980831b1e126461880370926365c23983a9011e1f1c3f687c50fe21f3c0078053026e12146c380ef072a2e3429d8c41197e084c04880570ada0ef41dc8459002213a4046877303ee111a02bc09104ea34cc2a3840f1b4216746208cbf0bb6084c38386f50c66020c6c784851b0e014c24c8c31006e124c6cb84730752023c25287cb10261f14007813701de0e545c685450a76152c02b88250c8a024c0a9851916aa07bc0c989c90ee5054e29d85470a96153c41388470d2e054c22184d516b1054e26a8b848127151c2a5842b02a5024613a8d330a8e103c6d0859d188232fc2ed82130e0e1bd431980831b1e12146c38053093230c401b84931b2e11cc1d4808f094a1f1c3f687cb10261f143f880ef072a2e3429d854b0122015c41286450126153c0bc86ed02a7188c5ab40938a8a14ec2a3851716fe1b2431186ec812312942b685b70772116427386ed0a9e18ac222408f8f9e1f140078053026e020c6c784931b2e12146c385490a96352c7da8ca30422024427280571abe19ec0478807095d02462a585491a963ed465182110f96204c3e287f10fa21f3c0078053026e09d469980831b1e126461880370926365c2428d8701de0e542398b8d0a7611642b786450c8212bc4038805011e357c1f683f31392109c049882b0ee6153c0f78518811f152c2a48fb5194608440078053026e09d469980831b1e12646188037090a361c0778395171a14ec6208cbf07ae06a45df8153009a1dcc048801080af014c0418d8f0926365c2428d8704ea34cc1ca84e508a2357c620840f197e36842ed859d1049014e13a8d330106363c24c8c31006e124c6cb84851b0e03bc239800f171a1c1c37a85470a96121c6af840f013636842018d790c660ebc2bf8c070f8a13a427387390fe2115c2b6864100a6352c7ab805d011d014e2a285490a760f0c1df805700a610ac26a84a716f62de43158697109220a2253c1f70ee605e2243c2751a66020c6c78499186200dc2498d97090a361c077847309ca11543a0899684eb0ec4041cd8f010634cc0f481d707b209d46cb84538826038213ac0831a660f4c6a58d7904ea344c5ff8d870dfa1bd42808453082a10246d086e31abe1b2c21284a688a7020c4cd8d3287d307a40eb80e084eb09d417f8c3084eb363c0418d33001e0f64047cbbf02ae33fa041c083193231b2041c083185e13b2041c08f010600dc01c8c0f1861023e2d08c6d001e079437a81d70e0633fc17b8cdd063a0c0417e8c311a260e440ab8bbf011e0ca41978b12811f0e245898a5d060e0a0c651408397fe361c04180ef01e230c417c8cdc8107363c1d687c508a615c46a585490fe22ffc6c3839b0a8e152c0418b4312522d7422c89c90776191439b808f07d20244049827487d32ffc6c385470a922d74252800f026e152c5a181f7171a14ec3b98d7902f310ac2a786ec811f003c2a3854916ba04dc0fb8b8d0dea075c29d8d97011e1dcc4118fb11e822ce2047c08701262fe42068d5e8107363c1d687c50ae2352c5ff8d870106121c00784530a8a15240a784e11366003c0fb87f10e722ffc6c3839b171a14ec6af8c41197e084c4e4808f08ae15b41e181790c8a015c3ba41798a9214143328b62811f0e6c22883e88107363c1d687c508a615c46a5800f03ee15243e4883b0fa21ce43e78bff1b0e0e6c5c687070dea14ec2a3854b1682246c09b84a51af2177439b83c1010605e42b585b7011e357c6208403197e178c044808d1b4218cc5fc81cd168e10343158d9709ce20aa047c179001e07dc5ff8d8707362e3429d84eb09ca022c0478d9717f21dcc20b86ed1dbe36822eecbff1b0e152c2a48b41094a11440078137123607dc1cd8b8d0a76014c1de8825090e1dcc0e68823101e177427285d91b2e3f5c6d087130dba2d222eec6af171a14ec6af84f11882153c65f85dd1055121e27484871b2d09d613a8d5e8f1301642dd83c08ae3152467f854b1f6a0f5c6518bbf04d201348a644538a8a15240078cff17fe361c1cd85470a962d945af8b45125a114c22883e91a963ed41eb8ca3177e09a45378157051613b61808c3087d3151c2a583bb07721cdc412808307d217542018d5e894f151c2a58b5b09ca10246af44958a8e152c21284e5142d123e2358f7b003616047ab448789da05ec6af8c410816103465f8da10f162fe213acc41197d023e047805307e215c40084113890e2f4a034c4951f19003e13a8d8700d2365c0898d5f09ca2f5c6998475094e10bc5268cdd001e0be4618442f8bb21fcc3a087e10f960fcc00183ae84eb01a46cb84a717ae34cc2a4854707463d5466e8275186200dc23d80ed0f120eba13ac48f085d01a613a800f136a30c2007c069001e000c4e387cf0ec209d4239811680d3271c3e287d104ea11cc25381131abe17641f98bdb186231240348d8698932f5c6998037138e1f3c3b0827508e615242a383a31eaa2d9c66e406980d235e25edcbdb04e9271e13a8473094e2f5c699859d074d09d62538bd71a6616742f687070dea15242a38d790c6609d44e38c4900d2361c5e9846b186203ac4d04069894e2f5c699859d00d2114c2288c4d177e31443e283a698a3129c5eb8d330b3a044c6af85d9073215242a587d107e210946a58fb500ba328c7ab82110b5a2092626c4a717ae) (q (ReplayFast.packedGroup 6 0x1dca238c5490a8e03ac077847109291e961eb81a88f3b0a0c01f822e8f132ffc24281a88ef303a410a882505be175458e47738b3609cc5878696832715242a581928acb00d408b446b9a123ed464044478f920efe41d85ee8753199429c406f8b6616d403781a8832733347da8c7880df16d42d9873f0aca01bc4d783bf0a9e0a04235849501de1e243b983a90326300c17b844683270f4c0c9477381de11e45fb44958a92152c64b8fb51a8511ae03782f90ae10efe03789af0b660f5c6a18495077e11ac3b985b50e7e15941ec83a920be1dcc2b282f7088e09dc112446b88f211aa24ac16109291dce01b846b87b20ea2037c5b50b661cfc2d681e50e060c743b983bf08d6322403780350052111c3ce8baa80df16d42d9873f0ee60efc2358c8903ca1c0c18e85ad00de111c3bc879d85063e2a3bcc773077e16cc2da873f08d63334076854f0ef21e262b2847317ee125c1d447798b6a16cc39f8773077e153c0ab877908d625fc0c9c5b317fe350c0f481d708f211dc1d48453032511ae2da85650b5a15242a3854b1f6a3d5c1eb8c7917360f4c00d80ed02ae0ea44d0847908e611ac64b406f8b6a16cc39f82770aca08943c187cd0e9a1dcc1df87890a9e055c03747898aca0f641d583a88ef30794381831d0b6616d42d6899507ae32240408f8a8ee70794381831d0b6a16cc39f85650b5a0c042238277092a053c0b0854f005608943c1874d0ee632240368049051e09523b9cf57009201b22a7c5490a962eac7da8b9a892b16d42d9873f020e0c04223827709323e3434884950a9e1dcc01c802b07520f4c1ec8baa8ee716cc2b282250f061df43e6873d0ba6189c3b983a907a635023b9c56507551cfe2a4854b19d23ed463e467b84f232822b1c5490a962f22223c5490a96111a109c2130ac5020e2b880930856003c3b9849518ba2f2c2078415082e314c6258c690b3211d404183a68c8b026415244958ae21dcc215800f092a1dd43bc864517be2fbc5fa840717da2f9c272873f084a19ec5f147798d221dcc2078415082e346c6918d2b09ca1cfc2078d1b0752166c2a4854b1a42109468b8fb5190a09842e888350f0a08940158ba707ae34a239fc5450a8e152c5aa866b0cca2d0c2878b5a892b1dd424a86ed0ae210ac007873f0ef2105433d47798b361dcc1d48d23190a339c17c8cc90c9203c418382dd0f3a1e84771878104820004112473f892a1bb42b8877308561e2439f87791a451e262b887730856079438185470a961044203841517ea2fb417c8be7179e2f8c5f7842517aa0c842728bd9060e2c6a24ac5710ee610ac3ba849517de105469144958a9615247da87750dda15c4215854503ae077c2a387790c8a2f8c5ef8bf5093e101c5f68be705fe109427281b716aa2d0c28884948ef3151c2a5840f082a346c68b84171a563484272842514d20f6c1ef808109323e323bac6ed001e166c5f2477389222f4a39fcbc117bd1bb6139800e8ae3024c215800f178e0efc600859b0ae230d420a8c1900720eac3e3873d18461a5e2cd827317f515c634b85708dbb151c2a5809b08051a5e2ec85db183a31046044571801e024c6008697184a2ffc24684731832166c2b883a68d2f17b40498c0108562f1c00787070dea151c2a586971832104c6168409183a13943198c230c4e2d5c2128c1b07a630a234bc59b00720eac3e787851e31024e00780930d2e0c041df85cd0826309460c8599082e30d42068c1d0bb20e6c2d482f7181a304410a864901e21de43bb87a50f9a0b744108f4f060e2e4c1418c048d933ed414645698ad20f6a357c281104241ac65e469788562f1233dc3d317e501a60b080688c8b2f042088bde8c83084c2cb8c8e8bef16d458540938602024a2efcd6309ca3622049c00f0bbe30d42cb8c2d077e1bf437a854503ae077c2a382f705fa30341a881b5182a1b8c10a86cb0126263c612833b073619246048c41183a176479445df860210ac5e3840f183a17dc60485df04260e6400783bf05ee0bf46068c150676024c61284150c56166460c409381262ffa315c0f10c921eba2fbc5a50dfa077c2f28099054e17dc311c2f706a117de2f28099054e1c1c37a83670c76180a2eec19b016117362448bfe8ae31cfc3e4454f8a92152c2da85b30939145e1ec8b9689db348c1ec8bb689d710943c444e9889a2b9a046c08d0f8d139e7918425106e1f444ff44a78a8a151c3c1877f0eae20ec05885f7031e1b1429c44a58b6a0134136823e893b353c7da8ca6835b06b42a28547093a29d2245c5e5054d121e2458bd2888f16d42d9844598723ed4627442b8152270a213c0a907d10efe2a4854b0b6a16cc6028fb518350ef65b48b6d0a0e288a1dcc42516850ea62a4854b0b6a16cc13acc851f6a345a0d4c5490a96326c7da8d44832715242a585b50b66327c7da8d4682f302c43ac906c82a7179430140ab8eb202aa049c485185102462cd8f12811f1394526408d8e7a1732041c4e50f8a1fc4526805385f230fa007c08316c209d4699800f17f200cc04184730752020c0468d8f090a361c6cb8c310f9e1d84029408d810612646c7405787522f843e74053801e2fe413a8d330066020c23981971e1d003e6bc82751a66020c6c78499186200dc2498d9708e60ea43e287f10fa212146c380ef011e003c6af84e5084a) (ReplayFast.packedGroup 6 0x31c42078417011d0fa62cc85450a9215c4041849918e200e411291210f061a443a684e1029e05848948bc2872f0f0c02981930b321bd42a481d70a8e0e5c2b8808309320bfc17c8c711a060e44670803904ee16ac32480f1044a4484193880c872f0f0c0298599035200dc07783ad0f8a1f3c3f887610f0a04641f4840f082e0fac112808f98a631a41cb808f05ea30fa1f5c27304fa310a1f4cf1918e10f0e2d48f4f032600441d283b705060f7a1d4c719218d0e5e6348199188d014e029827d04b209cc62185a91e9d014e2cc806f00a6024c0d48037075a34d43e340538326014c2cc90270b320e9c3e3873d1a323162029c19308e606a423a857100a615142a3802d00722e5c634806903560ea2029c4750b320e5c03783e907d61ce41e18825041e085402943c388ea1664037844f0c920f0c02782f9173e30fc66c80690d2244821f5c7c507550fa62cc85d50bb21b746298d5b224208943488ee700d22eba008c193072e01bc64d80110856024c2b88bcf1872044c107859b192e31f413b82f918f219241f48c8508a6020c1128ca70ef61ebc41243e98022024c61c8c9b0ae210ac5e78113192e31f413b87070dea151c2048413082a0f646468c930c66327c653828b09ca189c53d401187d606a40088c8508a616641d687cf0ec2123c64d85450a8e268408c814f031e0fa47c683a9193d0fae64d83e90926327a1f4c1a90326004464284530b320eb43e287f10fa2125464b848f07d6323427284590ade0fa41f643eb8352125464b8011190a114c0c98599075a1f143e7876107d61f2441d839700de310420786dd18ea324c65385d50c82189c2f786490d9631e417a8c8087d7123c8828bce80230ec424a8c97091e06a464d81930a8e152c1ec8b9b192600a41f58c8d084a00445a1859709ca329c2088c9e87d707a40eb840901c10046027839700de15242a3854b084a246c5a08b4315fa11443ed87d300220fac2b9449588e2326a247c5490a8e03bc0768c9717ba31e2229c0370072024c61c43e9884a324a0d4c1a90326436c2398bff07d200d42cd845308f233c413b910c88a711cc5ff83e9006a166c0d4806f03ca1c0c6428d2308ee34ac6948ce704ee08943be873d092a1a44247831d0b9e3484328862708a512563be873d0b3601bc2e8448f80b601bc2a2854909c202042e78d2104aa189c2c08453a26634da1f4c453035211cc0c98bff1a46317464b8599006e16a46c1879d19e2041c5db899507d1114e0d4819308f2312c642827521b50fa67c6828102ae1a447c042758b521e720d4c19303520f6424a84110826101413a8c650b3635645f98d6d09ce364a13ac1a907b2041c0f286f503ae1c0c64d828305fa0bdc0b386a319ee0c741c888448353064c13a81a908260fa20d4cc45035211dc62e8bb71ad2166c13c802b009e114c247806c88a71d1c3a78739106a2bf468c84251b12101c6aa41a998d22eec6b9859b04f2114c3a788351a3206a224ac47317fe125213ac193076e09d41f144959b1a111623b8d8284eb064c2398bff04ea0e9408385450a92075c0ef899509c20bf43328469036a111424a8cfb05022eea24ac5450a8e11dc4b084ed091f055c67844458a8a15242398107132a1384348806f0ba220cc3a6844508ee114a234c54503ae077c2a38413036214e2229ccfb05122eea222c4ed19e20a2601490fe84eb165c0f481d704ea114c0d4c1e903ae06a46cd427588e62ffc0f481d708ee36240d4c41501c1064e14484450326166413a8597093a024c0d484150f4a10442b184071a8e34ec5ff89c1092906a60c9859904ea125c0d4419383260ec4247419384ea123c23984690a9e0a242228093094e064c4d0448f85121114234848f0d5e024c083854f0a8a151c6a08be90e7e26540ab89bb17fe125422689ab13491abe2478289088a024c234854f020e2fa44ca8d411362129e0ab873e891f0a242228093094e123c24a839b08d2153c08387a504ea212c3e3873d07ca1abc4ca8f8c8d5f11a42a7806f0d223ddc140873e894f123c24a8479094e06a2247c5490a8e123a253c3d304e911162a4854b088911ae015859b164211ac41a449d8a92152c24e42898f1212541cd84690a9e00ac25385710d5e0a2424f8275109620163e7846b8f0a2eb2144c4a708d2153c13c85710d5e11ac041821f0a92152c1448fb507c50a2638386f50c6a0a24653862914e111ae10f86f503ae126439f8f41051e297417f838908d5129e3c4849508d2153c01582790b362014239847908ee06a413a83d3094d2016234854f04f2064c601873e8f5f17542ec86dd191909d62a4854b04e91abe2cd84690a9e01bc2a4854b0f5e3ed44028d170106353c39f86af1a81201621585630ae211cc5e984950a9615242cd87af1f6a0e6c234854f005609e4107806f074a105420484a71a9e34ec61984e51a8217646038cbd089e41d23d7c4690a9e01bc3d78c850106329c39f86af19251ebe64487a587a606a2253cd171a8e104c20284110ac634ec6a78225011617642534471890a2ffa0c9c0ef01da11c424a8653032511ae2a4854b08d5003613c859b1806003487044698f4a35043d28c890e0e1bd40eb863b0c5e1ebc6848391100a313c141873f04fa11a2402c62f00de166c1398c9d04451ebe3d282fd189e01bc17f8571006a))) (q (q (ReplayFast.packedGroup 6 0x7e45cd4bd980f62f5e4bd82c912e92f465e88ac297ab4314879838c97a70c9c4bb4bd185922a4a5e7c325065228ea5c2c5a916f12dee10585770aea1e6c5bd4b7996f22e1472a4b798c522de25e6c1f517352f261968335146d2f164b482cb12f52f0e199833514752f0654c82cb146d2efe0fe820b13e12ede7e58558976b2ed416482cb14692ed651d82c715112ebe18e813102b92eb6198833515823c2c4c34bab819e187a5d2cfb11e761f0a5cdc721208e1f0a5c9c2091e812e4656182cb14912e3e3588f3c96f7401c30f48418de62dec4208f5d0b522e145608e3f071238ca5c6c14b04860c7a4e2c6790d3502ce33c89c4815f02cc00180ae970b18b47244b7f805a01ac7a9882090832dec2d48e54903b033415d4631903a21043184b7b96f618a43798f5d158216a45bf8e2d171a0a3c143805b0aea1bec379866f170a2bd453d825706be0adc85489f2971b16a43798f5d15822dfc71686fb0e0e291c13387ad1c4221845c2c5770de619bc53d82e116152dfe2d4827d148e0a3c3348af3066601ec4c34b7b8de63d742d48e411c6a0e245608b798c5e392a5b6ca3b14960d6c51c4b69819a07f40734b6393c20b244f34b6183fa06c25abc56b22252d262da85cf105a20cc3c387cd1dea0eaa5a3c0e905bd2d160198b3196620eaa00cc5770aea0062590c1fd01bd2c7652589cd06be28ea58dc8271627211c34c4a7b95ea2ac453d835b1f722b0200cc2b704a600641524b0b8df60d3c1a882b715fb02841524a7b93e642c457a462b873618aa0d7c649035d29d60fb905094d31bec8534a67843a416a177c58d05dd17de13385f68acf00dc2b34a5d8b32409a526c5971979288e01983aa94031c3c5c749c98b3244824e3c1f321a12706389909090bb1b0c42e4861a1f2218224ec1f30939113e283844e937700c411249b5806a08924d9c5991f8d26c601983ac9357165c68c49a58b3a3bf24cdc5971e45265e1be8c769327141c864498f8a163eda2aac53d0aa924b638c88528a2f051c28b49298d0e43b21a1c35d0685246e0f9904290ff149c7f9487d872a3daa425c39510951f0e39087c2901f124487d480d819e3bfa403c1cf03b603923edc8d9058a22a23e9c59910411ebe3d6826f04fa36aa044c0890bb60a623d2c5031f611e260fe8ed28d5f1a3c84745df8cf20c422d5c5232081025e04c80971df115ce2ab87e9086515be31b8563882a038a2a7c2010ab9145e124831e89db019c2d484e784f61eb221ac0c70c1610d211fc5b5047d129e0fa815a893b141c7eb449590fa21fc2c9448f8c2a164a238c51f07ea420c2b081cf03a613f437d8ef688d7026415344698e5e3c2a229c20b01c911460fd902100f602ec05a813b02c5113e0bb83e887d707cc0cf43e983e606821e1c1f120890ee64e487510159004638c90b8801b003400881ad88562fca008c0110826102460f800d0326151c2a58d591b1a360c27284151866364c6b68627084a2d5a0d4c0ef01da3342029c5490a8e2c1a008c00d03260edc1ed400d80a600340d48d370106014c008800d189600d403787731a4106a6029800d1a42014c008800d189606b40c9842b17be2c440048d1b0dba17548b2400d802206b40c983c3009e0fa4014800d0b2e06a468c8bd1106506a603783ea801b125c1f483c303520f640088471077231640068cee877306a40c981e903ae03842a3854b0826102420a8d9b1ac6177c1dc43e983260f0c0278011035a10ac04183e918e235fc5fe802b0812358c2128afd0fb61d3c03543e988560f0c00881ad00de0fa41f5c46b18b10fa62cb81931a3220b441a87390f0a2bf421283e9179600ac11243e980de10242358c5287870f6423881930a8e152c5db842b17221054209840918662f0c5dd8baf176a189c21284e516ad004600883d9022d0e5e5338a6f088629c208bc1e903ae039a008c093035206b402984710022064c69180ef04ea2e9c0148ce702ae43fc3a5875d022d06b60298011035a024c0d4839704ea09fc5d343978602024c37e81e50dea15142a481d703be1c0c1ec849705ee0bf41c88995063a0d44270866508d206d41cb828117462eec4c98199065228021cbc5450a8e338c67d8199174a28820d6c053035a09cc62141ad84ee0a0428b8c4a80a7014c1cb83e9035a0fac13b84530b32024c0d4803701de0eb43e287cf01d21d8422882f7198a0f0c5ea43eb835a0fa41cb80530b3200441f580930b5206a401b80ef092a0eb43e787610f3a2e8c1e18b9087d706b41cb80530326113c2cc81a9006e03bc1d687cf0ec21e1411283ea889f10ac0418bcb17fa00e45888bec835b014c0d682fd091e0e5c0298599035200dc07783ad0f9e1d843c28225089d06b61d28571010606b42114495805a064c2cc81a922a243fa247c2fd07d209dc029845388562f2a227c1190a8a151c0c7844f092629d2228c0ef0c92268419482dc889f2f2c0cb8c6887d72f2c1e18c4687d3014c2158bd88787065408c439780a611c4089c42b17dd023e3ff884680a7064c2388053011e06a401b81130b320eb43e3873d04fa2f346b4411380a611c4678408f8b3215142a480930ae2044c24c8c5d19e200e413b822522423b9c3488bb702c21382029c3c300a6064c2cc839704b20fa40d4803701de0eb43e287cf0fe21d843c28119044a) (ReplayFast.packedGroup 6 0x13fc0ec84c0833f1b443b8819e981b04dc6064c8580ce436a369cf670da52f361998bcc9903292456182c5152531f654782c5157d31e6139825b1b6131de1a88aae98eb0d7c4f84c6f858a2a3a636c969058a25d2635d0011f9d319e5228c5b147d099613f826504e2389262dc1f714021b9c4e0452b8a563fea62ad13b0d31314638c8558989b17f431b4c4985c23c5a00cc0190c6e17f400c4c4783de1c3c28986d59ece1b52622c139095930e609a87671092057413f89c4986b3d247eb4c29826a1c5c85a90bb0c5e1da442689c4982b2bb456b872102be2fe64f98be783fa3fba5eec7130a1e3f5a5dac51f0ab52eae0e784fa973b2bd44f98b7b8a260d7c5d24b1d9476172c2f686f30c0a2c742218b7a963b2c7455f4b7b83ee13b258ec453082e3f7200cc5a300311d2617089668e77042403587490e7529967de80e712d2073c0fe8bc3179a27341ab835906a628e24b9c4fd09ee061c7c148ab8e321642430cfdb094d216e33b84ae902b1ee43e1459183ee16423fac71d0ab11eee1aa8aaa8ea73ed41ef469d839e080c0fe87530d3a2bbc4fa8bdb06ae3df45324753930a25545ed835706b23df44bc469d83fa073c0f6869d177e2a8c86287a70f720e341ab83591efa2aba34ecbdb0ab20d5c40d8f7d0f5243144f18359152d19be55f897b03ee25ec55f8a99156e2b0c38e84430b21069e0d38bb515820b14548466d92f625d41648986829b03cc0a64631817a3b6a276c71d0c62156200cc57d003213b410f807f051d0c3e2ac881b102e1ea43f38433061e2b3a2cacedb063a15ce07f81ea8ac3110c85a4431957e0b2454743e980562e7433d43bb8e320ee60ae8f050d310ece0a5831e861f431454d42258bb617cc41b883d1de21e143fa8224852b074425f424b85aa0e340d2c35706a1006600c81a504122eaa107c1f1037b0d7c41741a589da0694138826f003206f456082c5152203342298aed03f21c8407183b300fa039420e8423130e07f41f3850113e6057c56b866d0a4a2bd4573835f0d520e3440a880b0f7506f6138826f05962ed430e80cd156e114c55f871d0886038c1d9807d01ca1074211897b03da07f41f3850113ce155c0af8817157220243368525158a25cc55e41a5803213b41078605034e18740668453148a22ac5238a3b147a1c740fc844301c606941ab83b300fa039420e842312d207f41f38501139a155c40b88190fce1ad421881c501860fa41f5803102120ee20d2c019034e033452380e300ce114c522871d147606941c480e5040607f44b489cd163a057c5ee41a58032069c06681a5148e187451e862908a629142218ea0834f2ed452341a5819a187400c84ed0b2a291c51e83b301ca082c52284431ba23acc018910c82e3110c52240bb806202bc3a98224809300ac0268f3880331bcc5c984ed009209bc00c80bb158202fc4f9817102e740c457a417183e202a4379871506be0e343df876f1fba140428f81a102ee2b9a05dc4ed009209bc139801905962ed430e8ab70776096c2bd80b7017a15845bd401989da0124139826f02e22b0457682c503f21c845488019037a0d5c05d87c313e61efc187881f1f61006656082c504e2096c13780a90b2a2bd40d283570f861efc3b780bf13e60dcc28989c70672068c0b9803504520ecc3bd87831de21f3414a83ab1cd2006472b4171859615cc55f40bb819a15ec2ba87090e0e07f405a80bb034e0da40f5824b02e115ce1658bb50c3a2adc221825b04de15ec05b80bd185215864308e588777082c379862d16f615842fc840d07ae3afc2128ec0861f14443368ad6837b1bec37986e30cc21404579869d0aa906961628a910e4207e457a80a90af61bec05f89f306be144c1c687bd0f7e1ea43b783c3138e2ac40e1816f06a20d4c05e82d500320c3c6d78aa501ba2fe2024c4ed0de6291c5c98049206213b452386f31726012452580bf139a2c7452386f3147607c40548fdd186a14b428f876f147e290c42d8f6e809319bc0244171982a40ba024cbb50c3a28f45228443147607e438f88ab0152083c2bd85950df6181452580bf139a2c74289891b185a205c40c80350fce1ad4112844f138e1dec52181c502de05c40b9857308621cdc1f38049077613fc5208465016e2f9a0d1c1a3037a069261acfdd0a3e14047f18a42986730cc7558ea0986718a43178ea284971c243838edb215607ac817817d04960092618c1751f4930be0e1819e985b144c48d8f49034930a613782711b65307e00083aa983b029420e48618df61c1c379870110c2016c8654c1b8e36303260cce951d1a18a47454c1580c20952608cc111b6e099c6d64c1184fe099472e4c0f92e2298c1928a54975715dc2ba8f6317560392606c1f5203930260c68354980f01941294c059b4a099c6d54bd58e3607d45ea4c03871a27e434d4bfd8cf228025fccbf903c242525fcc7090e0e1c040f5909306412ebe3a3806a970b18a47594841970a21025d6cec30c523b125c2c62f0c5a387a420ce150c52384a276c8410b522e14276807f0de62e4c3798a4709da2b043348af3175a0d5c38d807d130e07d41c687bd0ece019c37d87070e0238cc1338e2110c20bd45d744ed851e291c27687ae97ef39441338e2297db1bcc86b4be7817a00925f1c975058e25a25f0c0cd20052f763368a3e97b7)) (q (ReplayFast.packedGroup 6 0x1cee3798701191d1a7630b861b19991646121828c899f050403d84cf1efd10ce0258ca708660334031861d088601fc7de897c886710cc2c881f90fea206c066871d00c601fc34e8fbd13110c5616a82e9062a11ac118881c8d3b2124337c679064e1a622c8c0cd00c601fc2c88fbd12ed18fe172831a8b23090c295c07f051910ce03180cd12f60ae6101807b01cd07163278f6c8097329c02582b9038a018c30b861b0c3a006421984430cb22372219c1f70fea206c3d48cab00fe14ac46d88e511a60c94166d05521a90ade46c88db0b250716660804a81870e8c1cf84b8809707dc38e8ca70c3a0ae406280c3216e012c317844315922adc5678a9b00ce03344e280e7109a213c0fe881f0ed21f044f48fb102b606643e1404b81860ae485b8ca7018a07dc38e853d00c6096430b861b0c3a006430287f5176e206c40b87a9038a2b0c5708aa711be0ddc5ed867d210e18fc025882701da0cfc5a38746838b030c0fb87f51036212415c90b70e3a329c062903300c6096430e82ab0c0a012c3a38787038a164425289c4838b07dc0e28a9e818718740318ca7057203140a7807f018618bc2218acf20aa32f2062d1492235030e0318ca700fe32ac06686170c36006437d870101862b0c47988df17b60d5c15b881d050a031411582e9053a0d440a4864f039e13047fa84bc856f0d5c5858ab306b61a72061c1f70fea206c42487a9102e0aac30e806304b2329c15c807f1956033438e86170c360064166843311a62a6c2c982b701862072219d0550b2103167cc846b1641030e0fb8b9b06ae0ddc3f3853d0df623344688433176e42cc014866f05d20d440b781810e8a278c06280c30e7519be54b846b06b2037c0fe89e28867181438081c9026210cc1db864f09810b360a7871d059a2a643378793185227143c38b028d3b197457b42b783ee2e6c1ab82b7046203340a7861717f243145858a9706b62aa434e80e696170ba458542b980c6090c00c870120e20c6c10d82b905ca0b847b98021205d333632c8c9a99970bf41474cc58de61c0426a86a2861f1bcc5c9404b83ee42dc8198bb7005201ac025804f009a0c3a660c6f30e0232fe26586a2997b1c5c221897d10a62a6a659c59120d242d2589c7a71625329e80a8062993721bc438859291bf23c4479859291bb237446f8592982b23a4475859297f32fe47b988cf0b2221ba5fcc8710b22234a5f0c8e111c6164a5e2c2e506392f0e19389c480c72f840314b1d85ca4032031c61301aa1bcc0318b1d130e291c56090d703ea0cbc26c84c70f362bcc56f80670e362f3a58ec0d500c6033430e86f3178a435c26c84c70f362e440338bc317f20b2c55b8b1d18312fe606a8bc30e2e28ec52081f5179f04dc0ae8769109a42e2031c063179e184c00c8cab11de197c7b94bcf80c60354655861d00322f145fc8bc1179e305416588db157e2adc7b9871d0886314432b8ac298a307dc6288c391035305630e8a3b148a28f4653871f0886195c60a46af8d5e12f260aca3b03ea2924628881b109232f25fcc0d5178a018c655861d00322fe416588db157e2adc7b981f70e3a110c64b8abb0fea206c4248c150cb22b0a60acbc30b96328a5fcc0d5178a018c30e80191476291451e8ca70e3e110c64b8a4117f219645244bf9947607d45e181c598a2206c0d2c8492171018e30980d51956033400c81c500c623bc4c38ad715da2b047b9832f0e420694552813517f2290e0fb810d1f9625b20d2c6fb0c262b5c5768ac1034a03343d2d02d1829018e03181c501aa32ac00c82cb11b614ae32c8f7280c7071430980d519561bec3798a4311de261c56b8af315da2b0438d8bc303ee018c5528679187228043de881b15ea3f643d28fb112da0d5c573850113e63cfc295840f0f11018e06a8613130e2bcc5e18019195623bc7b98ac115da2b5c30d80cd0c3a1bec3808c9b034a3fd465982e51f6a0f4403183209967184c30b87090e0e1c040a581eb02de3c34225865308c60c8457387a50a06205c5d2880906ae13bc58586b1156106960e781fd13e63ebc2888ab1174a0bb40d24c9b8c26261c06a8af31786006465588ef1ee62b040668c9b09c20f8c0338c1494cb3c947484a438032071406a8cab0c3a2f141658b9111b62afc55b871717863dcc0fb84430fea206c4248c3921722f0455d82e51e2d071600c8ca70cb20712357c1d101cd07163098a47148a187451e8443147e25a406a8a3b03ea1fd440b88090fce206c424871f0032329c30b86050e022e445e18bcd06ae32f453290b914821abc786814b076e112c329846308660c8452181c51616140c27786b11471299606a8a450c26291c51d871f147e25a430e8a3d088607d43fa881b10922e4465e8bcd06ae006440b8809194e033430b86fb0e0213840a58cb307ae299432882b7064132f64b48bc3146e32e633c869899671c040a5875b0896194c231832114862c2c2818a390d6205ec2774cb189a2435a655c21b043220725fbccab17ed2b260fb871d0c5e110c5678f071591325e2628c96995709cc12d8e6499531bcc7854ca7915222b47b94ca38cee1a6a650c4c508be12e264ec6590b25326e3ad86531e2d325e22f8f0c8f5f139c3d74c93858a2a2a63ecc7d1489323e26f86a2991b0d6c35586d09913149c27e4c87952a292c1628ac48ee3) (ReplayFast.packedGroup 6 0x25b440c86b508cf0a3409ec2030e121bec38386f30b82095c02f813d201e07ac0b180a902de041c0ce445f8096188418781a700d62f5c1018bd90e0204fc80682f902c50d0e33b90f480d70d0c03586f302b910ce37d8365215218740d8434380960c3c31081a7206a01ac66283430cca01aa1a1c04b061e10c45b1824b0e3a25b440c86b510361d9c288810d03ee117c30a834306ae0fac0d181c30152056403380e28687012c187824b08ce1c744b6881b0ece04340fb83430f4a04d4192815900ce10cc8038ab68867012c187824b08ce1e941928a89026a0dec288871d018e11b40b7886486871c744b688170f66206c3b38511021a07dc187804b0df61c041a187a3026207640ac835100ce10cc1ae876c8c2b012c187843116c6092c086845f0e3a25b440c86b5102e1ecc40d87670a2207dc38081d10f461e9409a815900ce18541ab886703451856025830f04961c744b68701102e1ecc23381d10f461e9419288db11b2073c035801908da2adc30c8615193911b6025830f0496119c3d2832515121c744b6813506f6205c3f3851100d61bec22180c7209a21941f3817702ea2af421984ff06a2330423647a386860c72233c71d00960c3c0358a43026e3304233415d89b2435a085c1d906a901ae310804b021616042c3861f019e0c3c0d3806b0416428a035c04b061e188408585810b0e187c2188fe900960c3c5e88621034e042c2c085870c3e033c380806b22920b9418e81d1214501ae025830f16c62f4438b810b0e0201ac3d282e502ba0c7412581311485118623083f509ed1d360fb8a008217012c379810b061e2f4406287a500d610c47a8804b061e2f4408580c50f4a2d8c025806b086219e409a86f3196207bc38b824b0767043462a406b809618840d383b3009601ac22f81350e2e290c338824a80d730a40258621034e096430283b303ee14f433c813506f61c5c2898fd71036205c3b387a921ea209c0ad85df218a1a9c084802905be0134035874d0f451e9654282c915310c462f086028217042c18783108ed306041b282e106a1042e08586f31962012c1878b6303de2f44085843102ba0ccc46d87690e02012c357853d0e2e006438486fb0e0e1bcc30285131fae205c3d983431e2e0c6c18e84670b82076433b859321ea179c1aa843282bb012c0ae87698ce2117a357c219043a0c6a0aec04b0a7a07bc38b86fb0c0a1c042898fd71036205c3b387b306863c5c18e8467026207640e881e10cee057487a80670866037c1aa861d8bce19121a1c2d505c20d0c2194617985e056a085c30f02160c460258621206a069a085c04b02160c3c2338bd1049600645b18673062240c421844cfa19e11fc3fd8800862307bc38b810d026e19dc0a7854d0a2225b453084e1103618bc40187fd062212bc241806707c30edc1d283e0899343d4355835d10aa1b42247c541131e1aa4405885e88cf2a341648aba88bf2b141648a948217012c187810b08620064818867288672aac1648a8685731efc3b78fa68217012c379810b17260ae402583b3a06a2d8a18ac2c913c10ae602586f31726092c38e80190e121bec38386050e021444086896d1036205c3fe87e707663c5c10c85c105c20ae416488db0b26185455b844320320edc3ad844b08fd0ae65438faf1511092e54582c91571042e3108b93034d018e30c848e80970064031804b0216187418a8613019a23b44778f7308be1c0403f84c50d5d042e031804b0032042c17686130866184c8698ac115da1c8456b82b915be033447688ef1ee61c0409b824b154a0c9452189f303fa1e9215cc61321a62b0456b80cd0e02133c5c68987154a04d419282b909922fb215cd0d31582133c4c38aed0e42290c4f981fd2145042e309804b00c6096415582d10f2603a4066801902160ae44c3410b8c262bcc56b87690c3a184c566854311da23bc7b9860503ee1c642338aa5065a042c30b44678c2623b447784671ee51da61768aec821704d433c837b0c36213442387690f4e209c0ad85df0216191a364c2e906a118fe4f9835f15e9186e38786988c2f197457a455386660e4c56044678e02092a219c73b130d0c46288810d0aa63f240ac404b80c6012c176c07f0f35092e121863e8097185c30d80190096305432c804b00c601fc066824b1f7a2612125c04b15de018c6538abf00fe033438f80190c36185c60a86fb0e020c4431780e701c6073c0e880b705da092c55143118032018c653804b157e0c442198aef00fe033430d8617182a1bec38080e701c607441768aa3019a039c0e780e30e3e02dc125862907ca10547624433829e1874270831580fe0ec436483de85db090c190881d05da11aa188c04b15de018c6538abf00fe033438f80190c36185c60a86fb0e0210cc55183150c5e039c07181cf016e092e33c8135066607d44298bc30462211c427902f0f4e1f041258310862b053c025806300fe033400c861b0c2e3054380831501ce038c0e881fd177e12f422f846715aa0434708869d808204ba18ac04b098a2b5457787010032186c30b8063182a329c55f8433154619e409a833303ea01fc066871f06ee187456585430df6181407380e3039e2efc08684a70ec61d9c3d388270f7a0c4418a838d067e0d5c63b443380fe090c0a5881d06420bb423580e28097006402584330d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa438d838d021a10ca0c0c1ef0302043455c8a8b158e2f8454e8377105e031c2a182e9026a1efc1aa816f039906060f7818115722a744178433826a2182085c60f0c1a056402580190e021abc10590e90a02427c0858c8711ba0ae65468bc48217183c30687010216043455c8be106be2f1409881e1205a306a085c1ef0c1e183437d870108662f8415c8bc505ca042a219c70f03de1c0421942b99572217c55682b9105d10ce1f5913d11b62aec2198f9c8527213442381cd0f4e43d40b785df13ca0b541aa41a38c1e184430681a3021a2ae45f08adb06be11b414941a38c1e18340d18ac511ba2aa42368135156a129c3b28fa6834707bc30881a308da060442f829283031c3c0f78180852707bc55c8a8b158e2a745568377105e031c2a1813502ea0a4a2a9cac9147d06061f58181153111b630686fb05d22b320b9c06b158227cc2a98ad702e60fae08681f506be145441787bd0f7e1d9c3b786168683235446b8f9c8347183c30688dd14c21c3c0c0c1350cf231520bec39302b301ac0258019061e05644c3817d10de21c43d1417d930a26244ba897f02fa0604815898a830325ec0fc87190a1e155440c883f191a1eec4bc417d92fe18444be80c7130a21bc4388f9d12aa05f432e898a82fb1c644b68819107e205c3c8851112f61bec302870116f63234193897905d225dc18d831d04620764159829106a90566187806b009600640be8af31902056481a89f482b32b0c47888f31f3a056457b865b11e223cc7ce860d15de2b647d78ab306ce0ba430e8afd1f3d056647888f31f3a1c0432f815882ff074425e415995de144c561835f0e4207dc56c8fd716f6043440d8819018a1d9c35a83eb03462f140e180a903a207840ac806701bd05f6035818102fa40ac576417d861e06041a0902b06e201ac02588ed11de069c05f853721c605fc0be8071163d10c63288f848683060418780190682031421886710e321974307860d17c2298409a8a43111a222c7ce44318e3201ac4f9867108610d06035804b00321c04357834108da19c43f348159e9e08bc01f80e28fcf1f9c1ab8ae10cba183c3068be11f3a22347d788d68fcf0ccc38c87c30f7e207c32e86158c1e18345f08f9d12da2232236c3330e021c6403589f308da19c456b446d9f5e290c55881310c290d0656088db10a50606187806b009600640c08aed11d223ac63e86111f3a2b2c81a83408867052c5e24341957e07d4199871b15e22a3c4f8835f071a1ef43df87b910921e441a08cb915450d0606386fb0c0a1c041728bc5063604c40ec8231132e0acc0ba829106aa2aba0c0c30f00d600641a0818106661f9a0c0c341061e233423681fd11a2012c0fe812d0302006403587e70e3214f4302881514f6234c21988d6902b1c6429e88cf11aa10ce33c835b102906060c084328fcf1f9c560446d86820c3c035801908da183430788e50cbe2372472c7e716f6222c44687a2919b0d04187806b0096233447a88e5206a321a472c7010d5e1bec3b487190a7a006430287e714f60e8c1cf88d70eb60d6c47287c30cee43d43dc4a7b83fa048247ac1fd11da23bc09048d191ea23dc09048cd86820c3c035804b00321c04236860d0c1e233464388f511ee23745e281d103c2050c07380e5016e01c2466c04b00321c043f38b7b13c2223444582c51f3a27345e281d1151911b65ce8ac086830c3c035804b003229ec1a080c508da1eec81a8b0a902b43d440a47bb83020d9430e446d8e3207dc23683439606280433c8a9916f6278a1a0c06b061e29ec38c81f70a7a006437d86050e021eec3b4834106661abc46d8ac515722aac7ce850f05ca155478b881706862aea1a0c04b00d60c3c53d860d0df61eec3b482a30c1e00643028341119a23741728f1709c239ac88b8e78919b1c640fb88d110bf2ae41ad8aac86831c6429e8b4705ca3c5c2708cf31cd639e44668ac5156a2b8c3e1834110bd233638c853d18b62ae455688cd15a12c2e38c81f7190e2c2c5b688d115912c2e6338c5b1593324c55c47bb80d60c3c53d86110e3207dc29e804b00321bec302870115920ccc3578a8911b62ae455b89e706fa3e74063896d05ca2f1440b831b026207643c882310e8a0acc0ba82910f752b26035830f14f607dc025801915920d5c5708b0b158a27dc55a8faf15b52c2e38c8b0a9593183c30686fb0e022d1c1728bc51e2e07640e884e11d022b241b94b4797c2316c46e4b0b960623462878a010aaa1b9c40c883f11a21b32581cab916f627aa570c60d0df60b84566c61d069e06241524ac9a13e0d5253dc1f70df61bcc5608af515ae0ccc5bd8c5b140227cc1ab8a7b0cf21da45524a8d80fe117a236c46d13ed298646988cf1f39048605f853501c603944038121036600f442149c583c2039246ec8f511ee164a468c5ed0c6d233635587c310bf19dc87848538cba3e723f3c8d911b61e8a3d2c71919651e8e32f8f9c8edb073c1c8461d8c1a1bec1a88353043a0ba415280211f39067e28a819e8c2b0b8418e443195ae10c4552446d95522b6c218c135148501ae3798431009601ac1878f5f17ad10c6187804b086201ac5eb8621034e2f6486e443180960c3c0358bd7040618840d38bd908622d8c0928f8708bf07840734431861e012c218845f0c42069c0358bd704961c745ec81f30a22) (q (ReplayFast.packedGroup 6 0x16f4129425f84c200e463f404984be01223e1c4c109c11eee2cb859d1d71194e6eb81571c6111be329846e8f2300b440287d2856f1e4415b47b5818a25ea3b2c0c517a626222f3c5e70ec90ade21982b68f4f1e9c4f945e78666179a3d1c7a313e11e9e1ac8ab08f470d645574631816e18c21eec39f073a0f723c8c43303ea07c44b147718ee20d6c1af8a088ee32ccc1ac8a328ecb281419289648e77246c3da83448da7143c808405980b2090234dc5151fd5196e38788688c3f37741568de28c3b131c2ad455983f2156230dc4c51e19185e266907a88df040c237428585c20a141a84295852a17e230ac5a117c9183e6e382ad1b910d066dc83411d111836317892c8c0b1bec38087708bcf256c19389568bbf0cfc413458f8a261b4a2a9c71f0719145e01c80351c0d133e38d838c89932844596835d167d123e07c812e88db11b431786291b7911b66dd862d1b81119e067843a84431c6c601402b80563cdc110445f975a18bc3168ecc88a319dc33c8b24886707e40f981f712b50dde28b90ca8687399c1568e768683055c708430f83a2117a15cc7e91f610ade4cf81ef14210ace0f98c2c83f70f7c1f284cd07a104ee09d81fb00490a4e2de828c850b076418e41a5803e04ba0d1c1cf20cd05f60e889c482e70ccc1f541598a7a2e3c24e414b874643644a4413f8a2630d44e3410b8cee04dc89d869a80d72c4c2ef404b821601ac025861100fe330431b828d01c63ed45de404b80d6042c307860d009600643798b930cb2069415b406b82161cec03541398fd61efa035c06b198a042a035c06b130e2b5c035830f1582012c0d3810b0de6057403f8aed0e4204e45528135064a04fa09cc04b061e069c03f8701051e04e4803806b00960c3c0d3810b19822b7c09b86f30e121c1c37d807f051a17041478ac102ba2bb4390861f0bce04fc1c4866505ee0bf457a834f13821aac558413f948642944f9413983a20bdc18e410b8272042c09ec20309ae01f47de81e10252059209cc13902161bcc7af413982b20a4c09c8aef15b2012c64080190c1a183c46f88f311e2042c09e817d13e904f6561872103f201ec10188f311e21c04288896d10321ad458e813c8273042c0ac82930096006409c88e911d62afc63e813f02fa27c209fc7010c1a183c60a8b1d15460c9c33c81730cba2bc209cc10b02b20a4c15c804b003204e40a58327071204fc09281a311a6233c2288340827f07e438c804b0e0204fc2c6858f163a278c1a0851112da080c03d88190d6a04f609e828504563ef40f0884303f704740b1413f8c1e183402580190e0229840d2820300f604fc357900d02c63e741708107111a30c446b414b8032012c085815905260ae409c814b024a068c0fd858d0b1e114402581f9068219e4500837683f7042c092829302b2183c306804b0032069403d8f8703c23ef20d1c12503f6183c306804b00321c0409f8b1d02c601ec0d2414b8032012c09c81f90e32052c1a181a30cba0aca1a0ca85058a28da159c60f0c1a012c00c81a500f60acc195c219042e0a12159cf9d1daa0a320d2c1a50b261f6c46441a591960b1445641a38c1e183446e89f70a222e941ab835908da2ad20a5c0190e0204fc3578b1d063a18547ce82e1104622341a087c106b21f0a09cc60f0c1a1c0446c88db0b262c7454c81a3065628ec09c817d13cd04e638088d90c1e183446d8593163a2a6433c8a890c222adc063837d0e3214f4302851112da205c41381a5158a052c55581750d62219455e813908662aea0d2c6790e32181429e8a8906fa25b440b88270f22206c40185110df613243548aab157a0ba40c6835505220a9405282b309fe0c2c2258463095a2aea0d1c70111b2183c30688db0b262c7429e8605034a1eec0d1865d1589069638088d90c1e183446d8593163a2a6433c8a8906fa1c6429e860513ce07cc4b683431036205c56281a5104e052c55d8aab0d622af4219c463099a3db21bbd02b190d0ae6025801915aa154c55c860f0c1a2f8447188e10e022c7454e832702fa183c3068be11606197456d42939952042a0acc10b00d6012c37988ed11de2bcc5768ad71e16069c0ac89f302fb0494228415980f6080c3798f0b158207e438c870112da144440c86b508ce04fc806816305c2041c7d38ab08217042c035898702b2012c00c817d12f631b4149903d12a90a4e105898912f621c44378f9d0e020ae44bb8679064e05cc818898a82e707c41af882f13f2186a085c1590de632c4025810b152601ac5798611159e031c00c88f311e23e741be81590e0205f464090e902e640f44fa4173958607d41058ad90a86043415c80c5154e0fac09a8af702b614843b18ae902ee1d12085c15902e6042a0d1c70f15122aac54c837d0d5619e458d41738de63d42085c15902161bcc658410b821640c40ac414b86ce11b2085c15902fa05cc02580190df61814380810b0666452454488d911b6279c55c8ac506fa3e7408685150e1e2f140ec814b157619dc24784cf157a112c0c0c51f09f5042e37d8019009605f40ac81730c1a184430287010216279c4f089e9111a222c4fb83770e3607d416280c70a863e7410589cd213e0ae44f181350cf20a4c30d410b8df60064025817d02b205cc306860f0c2207bc085820b21d2140484f81a306ae0dcc0c08ac515b6) (ReplayFast.packedGroup 6 0x156a28cc5210c79062e2fc855d11ca1b6c28e8672830f062c0c3409b8076026a269c3cf0a8614f456544cf90de1462261c2fd0c450ffe39587250ce50f3e1ff83cf0de60fd425cc0cf1ded11c631686cf099d10de1af84b487ff0f3c25c847107fe1cd421b84c312fa130c57e852d1389130e26184d315f910de1e783ff0e6a1c9c23884b90d2210dc3398605098e136c57e46058b4e0f3c1ff873508e212e429f854112fa2cf457e8331135a0f922f8c209071d0ffe1e784b908e214fc29e854116e21bcc37883c512fa131430b83ff137e11bc5464471879e1bcc29f85410a7a11c45b8853b878a2ab2238c4b90a820f3c398853f08e22dcc31687270d2210dc29d84d10ce6168c680453b8a820f3c398853f08e22dcc316853b0b462c2229dc5410a7e24dc49c83cf0e4e12e434884370de619cc842852d159a2b244e744b9879e12e429f85410a7a2dc43968b74897311c41e786f30a7e14f45c086a1132d11c61e784c712f91186105855c886f0f3c37986f10ca2193c21b84710e5a1c9c39a8461097113e627c8333064e264227cc99d065a2c5225cc6f10dd614fc0e086e50a822ddc59e8b75097217c42a0853f167a2bf4193900d164512e629f854106ae0d7c1ad8a271da22cba25ac6d12072133a238c4370c9e0f3c37986f10a7e150429e8b7108c30f141ff44378c9e0f3c37986ef07ea10e421b8ef687ff2af421f43cf88c20f3c32783ff078a2b1a1ffc3cf08e22aac29f853d07ea197c5b243cf88e22aac27c83cf092614f456a43cf88c20f3c2d39062879f118425c83ff09f211c4555853b0a7a1afc1e743ff87460e841cf8604879f018c1e78ad10d76164c1ff8ef703ce12d438544b989f211842388aab0a7e14f425c8b6489f311841e2853f155614f4238861d16ca1184343847108c2187429f8aab0a7a2d9457084f912862514031843f03c20fdc2c9868b219a26ea570c5a7147b13141ed44f988e214f429f861d1286251423084f9147a2b1c21c864f00c528f61e2846089f3169c27c461d88c20fd41e28ab289f3168c20c44618c3a2aac238853d0a822d7c49d893d0a7e2dc4570846107ea13e424684190b46018c8408a3c95c314fc29e854116e20fd429f853d0a822dc41e38ab2947b1aec2c983ff09f9187623885410a7a2aac5af853f0a4a2dc2238c61d0a5a2b84555853f0a8211c45ae44b98912124c25c461d8c3a156c555847114792bf629f8541167a0ccc4db4aab96063f74555853116052aae5818f5116062aac57e8b06961318bc6cf4afd960611c457e8b0315561ba429f81c703821b942a08b7716122cf47af89b70d371a6c1ab8f64961305cc7af89b6960f14fc2a08471144d06360c686c306a12c0e5558b0295fb2aac57e8b038a8214f456e4afd9556435c29f854109b211c45ba4ae986be1a6a555c0cf15552b8655581d3098e17e225ac6f9096a10da41bc8371e3d1a6e28a907d0d352aae1e28aaa89730f1425c497d8de61bc44be43cf8b0216141e78ad0830f061c0124ad180c610e421f83ff03c226ec2c9443783b610dc27f44b9897612e40f08701087d05fe472868302fd2b3e2968b42959b150c29f854103a2074c7cb8b4b078e186421f4ac987ee164a563c43908761c0455ec1e109812ad635b84fe956710e421d86fb20ed13e627b84f90df64202497c18d202d149e29384f68d7f1494497436d86da0e42302c60508711aee35d86bf0b252abe3088ef6955b033c21f4aab809610fa546c32d1e2e2c9a0d2c015034928f629f85410a7a28f45ae4a7f9026146253dc5430a8214f45a88b4d0e5a156a3eec03307de1f741d54a618a8614fc2a0853d16e20f145aa4a598e4e435a3f6c2ab186d1f7e3f687de8037006c0974a3d89a22dc21f7c5430a7e0fba04dc09b004928b604c802487db150c29f85d907d928462a1854118f50fbe04583ee941f3dd422a4a09832e146222ac53f0a8203bc22a4a0581f200924fcc4c71695279632482dc93bf16d402687c522961e1c84c45578e3a155a4eac6130235273e873855c938b081c2ae49bb8d1612fa1a5c34b212d267e326864b0e15118635d84608d0333dc67a81ea895b04340ad8f2f095919fe340867f0b2507fe39781fe932f1a0c4bec3c51d9e078421f49658e6218ea42dc13710b5258e1e280d892af1cb426c855a925b178c2014929a1de0094068805b0581246e12d826f1cb923f658384a091eb168c584860291e30e841ce85890af6180c20c48eb8c12209a474c5750afe180a006c00d001d137610384dd11cb1cb42fc411b8e5618ea08ac11b000a04523b8c9cf13be0b244ea44c98ee21322470c5110a0628b2402ca7914fe14344ee47e78a2220120dfc503037d16862d087e68d0f1a1c65048dd8b3e26ea0aec72d02b923663448b1c91ab170c6034145828a24a21b4c369213910b62a1842c91a305f418f48cf807e21a22b0ca45147a28dc52489690ac2291a466c26114b9232659d8a0f0a0e2ce2129c05b04a521be40887c882e305c452348698b4a08ba430c36d20b1217e0bb817514b1214e748827f1b69211e3ad84e0905f28ec4b48333149105c60b88a3c8f471e8c55f4095812a322a3d3c7a71581201628189da805709c401547eb858e0b2c47e47e981de11e44d0426584ca31e460247e78b3a166472a45bd8b36167c2d08ebc84a7))) (q (q (ReplayFast.packedGroup 6 0x22604585dc80eb0e041c28075196e446465291071b22355c87e8bf080eb0154687800707020e1419d82ad150d015617f81e303ce1bdc0ea81dd07061c141bf868102ce1a8c1e7405180a2364488c8cb700aa343c0f181e703aa07745d4868080ab0bf464c8c6080a3014466982f7221e0be46308d81184e11e464a405180a232dc02a878f0f4201d463082fd1a1e0cec00381e303ce07540ee8301184e1a04076830705b101d602a8ef10ef6294202ac051196e0154630807505fa343a03ac5db000e0cec14b405580a232dc2ce803904521dfc41d805501520e9410f8075160a0bfc687833b0d9606bc14d8d8b1b02355c279880e80ab2fc402a8c61006616748848fd480ab2fc40198051196e015417e8d0f032a0c046134055800e44443a88ef1055a0222028c0510066441c5f8405180a2343c1c28381194a355c2ce8055220e2fc4058830118c102c604585d91faa3fc43bd87830fa21d5c1f980b109c60d7440781af1b0101560288d0f070a0e046528d57184e441c2ce8bf1011606540bc4051870a0e0465285ed074a441c02885730dc21082028c385070232946ab8007220e2fc417f8c2704720d5c5c581e303ce0dd40ea81dd031e06cc3708681060e16ac18380ed011600cc2ec859d072a084405887510eaa1d6407487d1104a1cdc3ae87b1107a0b641f989ff0d5a190c02a8051046a04444d2817b0c16055419b8f0284730e141c08ca505fe309c076910717e20d5c2f683a5000e108437085730bce08ec11c85aa8bcf0e141c08ca51aae022c019859d072a001c1088fde8b5714041c08383070a0dfc57c8b0115f614cc3558aff03f240422b9c38106fe0dca2adc549209d154e3928c3c8a9f03345f34531819a114c39890e9082e18e225bc4b707a114be05483c28a5b00f4502452383b20d42241cfd709061fec40c42e58d120b9419045218d7a1b2227cc733009618ea26ec36b1ef1134e34286a2897f113486744bd81e227920a6c14d03d512d620d892d08450f3e1e787b488e30b040d344619e1a3b620a1c383028615cc21bc685063905a60408168866f1c543878336846f08dc39b42f18b3e357446e42d7886e1c2437b846105e218e416b42f199ca11c400381e707060e145428307064a331c4ba82f10152403a16bcce508e2079c1c182d70592441c552900f091b0c944c34471800e0e041c1838506fe2a2454c82d7060e0a8c1508cc70b0e320a230c7090dee0e141bf8639034d10de21b9119176232b221bcd0522320b5c0038383070a2a142308ce505e610da230c461000e08c41434461800e34bc133911905ae0e1451a4437860e331a1e7c3870ec90ece70e8ebb08f23b22004c3b3177601fc21b83cf001231a40238f4f0aee1b7420c44379ae6003c31787070dea18ec0048c6907662eec01f81e910d20a0c64f82c11386428465d83fb855a2a421e7c3b31776108c1ec8d8c8767019c08b40099ae6003c64c8d2b0012351c1ea8bbb0cf61dfc41d83cf0812356c4cd83b280131bb400783cf193234ac2048d5b082a366c6b9800916210f3e2158bf4877341bc41043b3882a366a106c7130da9080639986348397144c0f99010838b202c400419f8cce195c2c9418b85fe059a0c0c1f31fc9026e2a18181079e14fc04d84d30a8227e20c0c09b09a60f3c37585430382072c37285410a3e08340c084c709b2136c5a08b3516a2269c19983b318aa1a6450a8107109e08042d58183036a1f045a783570aa5060604d84d109a505fe26384db16a628545a089a70d362ba459a409b89a6026c0bf851f0a42169c2ae855b039e1cb4296864f091a19ca0bfc09b0b4e134c1e786e90a8614fc0e381c10dca15045a5817f09362d0c0b68b370a6214cc5ad8a1703022ba42fc88e513521bc40e286728137134c0b683cf0dd2150c29f81c703821b942a0809b16962cdc0bf818b16b606042fc88e50de22d641dc8b430a66285c1af8ae9033e26a408381411f290ee6280816d166e14bc244861b142e3db427c8436831714c42694181840e26a41008a1715d22b3a0bfc46109a5026e26981810af615f42d1817f0316073c0e882070772156c29686f10dde13f41fd8465097e108c1f283cd01350ee628f84d28317062c269417f89a605fc0c5c51f0ab905fe1e7854309a612f41f2806702da28342a08a150dd607040e586e5039e081c4ae818b1e1a05fc2f383b91435062e2a084d3097a0f3c2a18a1508ca147c0c084d307b60f9402e85a30afa15ec2ad86ef09fa026c211418189a612f41e785430a8206042c0818b03a2081c2388f97142911c67cb83fb89a614840b683cf0dd2150c0e381c10dca150459a8b53134e0d7c5748b410a3a156c53d8731066611c45a7418189a612f4290816d079e1ba42a181c703821b942a083fb0c9a193c0c08b35142a12d428e8bab0ab912f6291854e896b2d4c5a0851515d20d7c4d384dd16a2236425a832716310606325864f0c9a134c25e81d903010fee269852102da0f3c3748543038e070437285410316081c100860507f62484493889510f2245c22e8ae912390fee2a086e50382071c2a186e9079e134c30283a30316073c29086bb0b26185c28e83fa8a431c9c290855a8c2f134c339872d176918160c58201040e073c0b685190a5a1474339817f16822cd45a989a715d22852296c4fb0dde) (ReplayFast.packedGroup 6 0x3440188629073e017410b803f004a18dc07483d5076e027c05b841d0846039422983e7014a0fe4280820914fa0aec5358a63149e0ae421a4139810a3072068c3d71d8a0f5c73380310c5e0e7c02e8217007e0094028859901d20f5c2da85cf10661f345118dd301320d0c5a440918d2e4124048405180a20f541eb8eba810b086c02e839f007628b2028c05107aa0f5c72180d1043600c407486290b2e02142da85cf106220ec1ea83d700ba0e7c01f80251d5e02944cd8eac81a303a40188629010a165c2da85cf105a3bc43c380bb07aa0f5c73840bb855a176c11f800b053102161ea83d71cc1014601886290b2e03a4111877d0e7a07742e9403181d20f541db80d10b7a01445f28eb11cc634b46988ebd1b9e18b4042803111ba02ec3c1877f1df61fbc3ca883b08920b4416985f5086a04e4107405187aa0344074805d073e00ec0d88025043601420d8c09900a306c47588e631d7a014473941b18b7a2f92068c0e907aa0f5c06881cd0362117c31b80991cca0fec73a41cd80ba0e7c0e6821721c906c622f8637083a029403f8a4f1cca0ab473a40d1873e06c40e68217007e03420e6c3d71ca106c602582c081d30f5c07440af832a02ba074c0e91cca09f472d40e984c6099c7484005836203a40028e2481d3098c074401985823c0400c8310836309f4074409d8bca02720d7c39f0796325c2c940ed806e0eaa001c00303ba0f5c03c807f0e8608bc07641118b322d22076ca650c2a38c2074c0051c42099c719400584e6246a001c1dd036206bc1eb822504fa03b4088838903ce087c2da8e23000601fc10888d48007079c1eb8225043e16d471185af0ada15ac0768dd705f238ac08886950d2607742cc87930f2e03a43e6800505ba0c241828003186d001611281dd0b3200141d540038f261fc4074821907ae317c6318e4707aa01741db839f05be0cfc19e833b105220ac71488030f6e0ad480980031c8a02942968e4d08ae116c7c784f080071e5c3e687930fa2317c6328c63000e0eac001803307e2371421481bb03da073210fc22507ae079c0768dd705f204441c4827d03ba16640d785cf105a20d40748799046a08dc182821e846f0f5c7158389059e0aac61b8f17224e12f47264235844a09f40d781dd0b32173c41987cd105a1e1c0f383d701da375c17c8e2b1c460c1c60f824083cf0f5c076811107120d5c0d7805d042e00fc18085a905ee1e740f18de703ce3772114c7c70f921cf441d8b570b9d0446088830105fa380a088ce3d05fe375a076c2250d2a1a4c13e81dd0b3206bc1eb8037045208d46318e3d05ea38ac07681111ca63d6c3e287c70f9203a439e883b0b9e15ac2b685af0bde0b7416f86ab21ea0cb442a89a108f61b42088c0ed006e09f42cc86910dbe0eac3e287cf0f8e03a43b0873d0b9e15b416e82df065a0ce44d0811108e6063c02588f520760dca11ac2f703ba06bc01b827d0b320f5c17e85a91cf61e740768e5f0b6a0c1c2e7882d10661e1c07487cd0bee08f416c8f5b1cda0aac19c903f1d5108a61c481dd006e089413e8599035e0eac3e7879905a508961eb822505ee3942112c3d71cfe0f5c1128e5105fa3a9a112c22507ae0c0472842278de21c0431d422586ae06bc1eb805d0606085c01f85a90f3a078c1c483571cca079e18381e683bb0f541eb8eb907aa0f5c0ee8e82813b122c151809d058107760d783d507ae01740ee8e43042e00fc17b82fd0b5239f474b83890f3a398418381e303cf2a647b08f5d071e3de43778733039e280c1a88b0d06ba2caa0f1c39f06320c6c0f08edb0e0216fc32584b70b26100477b41dd87aa0f5c13e81af03ce07740f18e7c83bb166c757827d05aa088c0ee877b0efe1df475a80e90f2a1cf434b856d0b6a398411282dd01da381c24891271e2e2a720f3c3d507ae3abc0f38e7d0b36349c69286950d2609f411181dd0ef61dfc3be80e90f2a1cf434b856d0b6a16bc730822505b60b740768e0709020bfc3fc85df1d2d08961828327043f30dc108c2ab059d079e1ea83d704fa078e17a82f91d2e145c1c482270efe1e5416941dd81e2088c3bd877f01d21e544f28305064e0c1c16787ed1cc1075604b8928836309bc30a41af87ae0f540ea81af0362117c03f88688363075401f81af836209bc0d741d59d1218bc74841b19c8e18bc72841af835e18bc30a8eb8835f1854757417b819a0b020bcc0cf155d05a62f2846a815b3f0c08a408789e611ba042c8dd0efe1e543c187570ef61e1c2cf80310c5a02ec05682d105a60bc40058085010e0ac40f8838b0ad6175c120830b061a3c0a0aac4611f6902c612182c08113137c0b44075864a414a02ac27907d101462cf825b055a18b4112400780ea334c00382f9184d001e03a8cd3000e0bdc630400780ea334c8878d8100a2362c23b80551a1e0664077800703c6079c0ea81dd006a04643ae87810d020974875405180ea334c02882d708260bdc5f88c61082210146c890fd1aad01d603a8c6106020154687800704221bfc1c086f703aa07741c18385184e03b40588d8b036a06640aa8cb7194a44648838d571b221b8c5f8839901161b2c0178089140e27f411b875082ab001c1c0838502a902c602882d7082602c20aac33b0f3d02c661380551a1e2fc40ca81d503ba06c400381e303ce0e0c340830713c5)) (q (ReplayFast.packedGroup 6 0x37dc324822906660b5c6f2422583060bdc0cec39d11ce14141788e0882ef124c12e40f18a9a11cc1d1825d093205dc1ab82f5033a08d470c8de901e2085435487f70c8d08560e5901103ee21aa0cec713073e0e841d1908d09ee076437c86a509820c740e5889b112221ac45281370cee0cb40fb8c5482ef1c4c2a6839f07420e8c0bb8dff1bfa304c7008e050a260894435908d09ee07dc0b781d903b61be435286fb0982110444d842d112d05de389854d0a7a0e741cf83a107460bbc11a8e191c12383c705817706720854435889d03ee1aa47eb8817103220fc0ce86cc842b0e7c70583a11c1e0e7470483a31c321c4c29e81f31fae205c40c883f033a1b3435488e6833b30ac36385d90b3a32546ec82f71bd2085431585b70b72209a0bbc39d0a9a08d470487130042162417c8877112624440fb817706be1274120881905521ad441f8de5033a1e2c16c42f98a9a08d41ce8e09004216241ad82410552379419d8de905ee0bc664a8dd885df0e841d1892f211a13dc0e786ef05e20d6c17742f191260d7c177c39111b50b7e1b788da85bb22841e1891285b702041ee42d98d9a1aac3548910843f1aa438a86d083cf0e741d1821f03ce11dc23d8eb4843f0e741d083a31c0e12847068e171c36139423a821e85371e1c02c422981e20cec16f878d0535087e1d083a3125608a4846818309ee24d40e786ef0abe087a16bc241054904fe389813e85a7012c7f342d18e5e3d72167c2e106360c6437c8522857314bc46d40598b760162158c9090eb62502151c53708310a860f68021073a14dc05f84b485330e7c1d08466852f0e841d18ab484df0e741d0841884bb0e741cf83da84b7144c0f98713131e41847eb41e3873e0e840f1424181aa236a11fc6130a6108d61128235114d08f603f83de8477241c3ad893c847308e44a6871d12a108e638b8719129508d611a894e846f22443ad889a846b141c4a4422987420e8c58b4225844a14342898944844b2284282889c843f087c28a85131261087e44c850f1141030e2658683018508461cf83a30282133425d41ed87420e8c35b852683cf0e741d18ec71d6e11e470d41e38c2210e20c1c1832119077617c8966839b0b8421b41b18d0a0c740e88f4282cf20bc00a41398fce201207cc7491f21014628881808007230c45782c9116d000600183d70002006639581670c75000600086650005000602880f90002033400c40f981f2069a081c5a30c0503e6869800281d302bc0d340d1826a0cb485d400380a203a40018a48815f012c0bd40858b46193c1ff405da0ae07f40f580e5016a3b6a028c00100fe235476c807900ba170c7ab8c7304320f5c0288023073e012c36c86d70e161a242d1859280a3235401180cd1db2170c10c839f0b46164c30186890c9e3e8c1778155014a05e2018c4f30a71008e2f085e51fcd005e1398e4e802b291451d89cd16f6292a000c07f002a000431b8023002e000c579402387ae117c00a863700a1005603f8014803f2de464c8102802f2de41378c18802b005c46a80cd0029005e1cf80230062007c00b80af00020a1c074808507aa0f5c00a81d303c203e401883d701a1005600a80238432008c018401580fe06c400a85c3027100561eb816700fe005404283d500020e7c0748031002e01f405780f98c6e117c60780f882730f5c0b3839f11aa3be42f5813883630f5c0b3807f002a021402e839f1dee06c41e88683039a3b6403c90ca839b18dc23841b18c6e170c238401587aa0e7c00a801f0062170c46a8859012e307477c41678e021bcc35141398cb219a42c9411d8caa19842c94103820618bc5c241039d6218b475e40f99d0638c42d08be481a304740b340b98e5e134a04fd0bf148d02161eb816d06fe0e7c03c807f04122e4c37886f30dea1ca4397809f0432235476c80cd1ec63f9c04b85950109027e03c80010c6e0f541eb839f01d200c400f80232036117c03f809f150229f45418a5503ee19e41968a011c6240a474140018c6e0f5c1cf8217007e01fc05c800117261bc439780d511aa03a4018809f1502007c80d8a55065a1d0c1174001817218dc0018af30c6e02e4068807f07aa0f5c33585a90f3a03a45388e931d221eec00040d180fe01f401f821700ba16a417b879d03c603a460740b987ae117a057c6852035000601880e907aa0f5c00080af01ee03e47308ebb1d6a39f42da839b0c92173c41686411ce203e475a80f71cfa19241cd801f01d61de2057cebb1cc23abc70385b50b9e20cc4188757107602bc17e8e96815f02bc2fa899b1b9a1b2c756840d1d6d000601883d501720f5c18083b3020603a400185d3105a20cc3c387cd0756000401b8ddf1bd637ec2da8307048102e61eb80e9006202e42e7882d10663bc43c387cd075600dc06880bb1dea0aac18083ab006e007c1eb8de305fa0a9415082f70bd206141a840d18602377205cc0e90ad6000c41c85d2813f01fc03e897080a3000c540403187ae117c04f803100a2166407480b91ca6399c01c85b5161e173a05cc59901d20f5c5f281b11c4637145a482ad010a38a204fc09f010203441cf805d042e00fc0128051006203a41ea83d7027206c43148599039a3d6c1d3803708e607745a48dc71bba02e409741dd8c1e02e4097861e839b18a411441b18c5216641148a22813f) (ReplayFast.packedGroup 6 0x8403588ef00221cac00e8b9311b5007600e858304aa3eb416288ca80d70074010858304aa052c46288b306f601ac008839d073e20347d688b91162150c06380c3046a057445e886d07b6230409b867d09aa42ec0fb88bb0ec61d9c3ff8745103603040b78bdd117e0a5c463414b80ce06f2010c39f07461d6c0f1893f046a221409b81b100420974035801109aa1364499894b0e42290c45181fd1fde00440f080cd1f66052a0f1c011036227547d98637029605f47c48005115906c6010823500221a14035887100fe0a3c17b86650cd60c7447b88e303c20fac5f3888c8043004446d81b105ea00820dfc67d018101ae0df801100d6137c16d406b80d621c20dfc1bf002201ac11a886d03c62754162887283c701ac43682cb110906fe05988da80d706f4035801121a6236c197815d00fe22d446081f5002219ac33288bb118e0d6c28786ab2021030e0618010837b0e741cf83de80d701ac1978183846e22b20bbc6850e5a1364351414b8d0a0c7a059d0d3002101ae46d836100430b44008c021030602cc0088333042100461d183a1016624bc0a5818302ee07dc010871903c600440358899044a08544c6855480d702cc0df836905aa060c0bb802100d602cc0df86b90ed2234a035c7190cf204d403540b38296060c0bb81f700421c640a781e3037e02cc008890d112608a40f685371222140c2aa881b0ece212411c815b020e079c27084a3197206f211cc183037e008419982de829700840bb8719030606fc0598011029624344b681ed10362444401822914860cb425f81bc8453060c0598135026e06f20a5c02103060844199814b004205dc38c8183073a0e7c82e815e842306fc10888da82ef078c0bb418383c60e741cf81830452220a0c1c1bf004208d40c1823710da172c81588848307004411a887b004206fc14c82a110d607cc0f181ed042a060c52f4235873a0e7c114c07d07bd085610a85030a22227210ac8a10a162512108c3631ec1078e81881bf8b1a15ec008867282b319e40ac41bd873e0e8c487875b12010566196874c8297004447140b38b1a15ec008867303da40c447380b3004205640a585ff0d6214fc392833906f20e741d08419083a140429b80a9037e1c6c16e81bd0ed506fe43088da82b3004447185ff073a0e841518503004206fc38c81e30bfe1ac429f872506f20564112889711360854120888f0c16209c40b855503ee084443542158e323ec440b81bd9ffe209a0acc503004206f440c86b50bfe0e741d08861042902ce47788e7016605da060c44d188902ce11c802100220a640ac86070c12247c47f81bf0a06090406083271f62206c31280b282b30044471823902b2110c14c86b10a7e0de401081bf0a06154440b88270cf20a8411282350b9608a411bc39d073e08f211ac1f30aa2206435a839d074213b42f690af042b0ae420e415985320de40108011123e06fc060867902b20a8444b420183ee2eda0dec719093906767e48554802319c40084191826e129a0c1c58d0af616242c1839f074619dc33c84950eb621d2058c0cd016103c61988b7a8023097426b801101e205de2c6857b0b12160c60a414b873e0e8c33b867904750426199820e81e3134412e40c1873e0e8c481875b124500862c6857b0b12160c46f4011873a0e840088535017e106a008c02112a6222445381770022236c27c88f080231c640fb839f07460ccc0608699002219e415840c1909a213c40f87c1093a0e340a58359122900860c1817700420904060888d07420e8c1af8b7b0a26085419986a50d5213dc44040c187420e8c452835f0a26085435286a909ee251a010c0f1030605dc389854d07420e8c0ce84f7046a008446d84331f62206c40c8823109220fc3e080c1114a251c1af821e81830304435822506661a62060c35f037a087c199888080430e8c1d084f708e61c4c29e810906ae008437887330182221c440886b10e62214354849d06ba0df43048817104e19dc33c823710e90306399835707460e8427b8107073a1284389853d0b1a15ec2c4858303ee3f5c40b820106ba064446f81f71fae206c42486f10182004434c8679046e13144824237873e0e8c3ad8285121d0306378832d02a2030447d828511f10306378837d10ca03040638ed712160a144814201914a223c44e88a3044a0df435488ea804322340848357004216241ae8391054a235c0e78352833b15340ce908d046a21c4352821506ae1bbc389853d03ee3f5c40d88171032212441f86cd0bda08041af8f5d11b508a61cf83a3117a1d6c45942018df61a94452888f06fa089434c88270666182446d8201114508961cf83a30cee19e411b419d8df61a9437c87130a7a0e7c1d083a302de07640ed84c108820894289886b114a223c44d889703ee0df409b8677033908961cf86f90746076426081cf0dde1a9410a822511b63ec41af881b10d6229444d884906660042112c357072106763058a0a82130e741d083a3042a1a9435586a90d4e13dc4888947113a22041b08c4702123a6474e8ea5085e11620c1c5350452060c389858d0af616242c18c9b11ce07dc3548fd7103220fc36685ed04dd03c6239817701e2060c09682250452381417e819c8453060c28288e6844b08940c1858d0af600842c4858307420e8c64d88f311ce141470c8e0f1bd2)))) (q (q (ReplayFast.packedGroup 6 0x14e007804d84ce0032014c0290ae200842a285470ce204a4096896080530034007802904c2166c0108473136a440c3c180eb0ebe014c17a8114805300a4010804d00d60ec45d3406b80420ec4006823100d6024c180804d001e140438381e90dea075c0ef8ce704d60bf41c881b51a0e2fa416081990ee20e24040895a80d701340418c4a809b01ac01b8093009901ae0078599004211cc1d2806b0602024c036819302c602b20c9c0210a0212844d78cd482c7063c01085450a8e135c338896080db024c0078599004211cc7dd406b809a041c0078599004211cc1d687cf0ec23194242836e809b00842b8849918c900a6010802901260ec4026806b18950136007804d05020084014857109320a2a035c269009b00841d880290126003c2398ce71886212c016827913461f3c39f874f225100a60268163135e003c0108473076200a46738cc30b323eea014c021076201340b189af0052019c007847300da1d2c3a7875d0f9e2d9c035406d850200a403682890325058e0108cf104d20ec4691404d801e0034136802108e60ec402690df19cd01360078067001a0134014826d00da1d1c3c384a500420ec40b184e506d2310413482ad195d0da60108ceb04d20ec468d416383ca003411881d7020e058c2a3828d12dd0bd62b282f50351045601084730aca0454077836886df31748ad8c0080af066402b436d98ca0a2e010849f004211cc8148d2883bb00dc0564057806e015a0b2c5e50dbe180a089c261204d020e1d8802080d72e7c3e98cc8804305940068231001e0084135837b00d6020c180909a81070034035800f004209ac1bd8081132901ae0b283710a8a1524035402182ca0dc42a28549004201ae33284e08043020c673800d001e044c0a78021174209b486f4021829e003c0418ce70b322ffc6788165001a08c408983710d8a05842b889b300421f1c0cc873d19c61b7c17e8d03000a18a4035416581060a2c00681e5001e07a40eb81df0d0209ac1bd816501020e020b2c1dd02ca044c1b8836f0dea15140eb854706d90a2e0f481e503ae077c694868104d22ee20b2c11306de15142a383bc8107020c2b881e50516075c1ba8165070207a40ef8bb902ae1a021c0c11306de257a1bdc11306de15142a3837a86eb1c1c1b88553001a003c145811303d207942a281d703be152c3408d6d04d601fc1cb436d86660db44644083820e0dc428086fd0dea0bfc04186e28517044c1b785450a8e0f64006823106ea0c04145826506f7275c537850714d90dd61ec81d703ca07740b18f8c83bb19941b8411383ba11dc37e83710dea140408986e305fe15c20eec6fd06e21bd428081130dc62ffc0ee8d2308f60dd2134c00f001a09a43e941dd97fe0dc40ee86fd0dea140408986e306eb0bfc61241dd86de0dd45ff844507b235a42138bef0812355421283d31a85044e5ff837b03ba348c20a811283bb0dc436f8bff06f634341b786f503ae077c23d8c25072207742a285470f46140c28889ee86f711dc041437186de0dec1b889ca86f715142a3801d06f6140c2848a3286f7151c2a2801d145e143c51543798a0614242858a330bfe28c21bac3750a1615142a3854b142e14445aa43758a8a151c2a58a190a06285a1b8c36f0a8a151c1b88b9914410dc62a285470a2614345b2436f86ea15141bc837b06de14241b88af086df0dbc1bdc37906ea151c1b8837686f3151c569837915b60dc41ba43798a8a141456a43778a1e140c57543758a02077c871436f8a8a151c5724193809a064a1b4c1991a190a164cc895906b6256a0dec67d1889031e0638285063a1bbc0de43638bf61804186434b8cd2196416d40a5814a17ac152434381ae009219fc35503d60ad47e6433d817e2d820dfc7d90781060e86c840d125d038605b80e080bb060c0df40118022017208ec01102390cee008852c833f00440cf433980221aea0c3c011030d0cde0088928864f00447a6431b8022415a186c0110cfd0c2e0088630861300441bb413b802204ea031c01100c504860088120860f00443c443058022210a17cc011219506ee00881ba85e300447b942ef8022299a175c01110c50b7e00886b285bb004476d414980220522038c01100e10096008802485b700442c941d5802201e40ea80e485b304dc3909032845307cc114413f83e604fa112c719044909a613489de85af132c4cb42d580ce139a061c18501850b46390855885731adc64442b181320d2a04dc09b18410aa604d8d1e8547026c5d942a1813635da14cc09b1ae10a5e04d8c90850f026c676426f813632d212ec09b18ad095604d8bea8483026c6be423d8136354a11dc09b1acd08e604d8d3e846f026c6b54235865230e2114c7130b1d08961968c50842b0ccc60d421183de196a0f6c32517a9079e5ca81c483a32e540e841e38136342a001c00303c624640ae82ab0fd5000e0ae82ab0005078e162815c83a317c40e2c7db02b906f60e88390836304dc19a867707750576655815c83070714428416f8afa162c301415d842e08640ae8287115d057610b82190009052e0f9865a818f1be437883610eda0d42061c2eb06a903061a8834d0bd21912047cca3011e216a059c69f0d421c2a035c5cf074e15ac2234021806e03bc61d83ac803b142c28a85111705004605988db00220b2c0c14011846e) (q (ReplayFast.packedGroup 6 0x8b60fe822d0a9e093a191c32f064625da119c98515de2a8c0f6823104663eb4547411b8096046a1b6c9f506be2bda128c35904a10cc61988ad886d331d4578435593da0d7c57143498e361c5457b433f93160d7c4aa4331958626244fa83eb15ed09e67188e9104f236d218dc31b15860cbc4c4431b86620cd44bd426b863609aa19dca3b12d20c9451b42bda1820ddc56d429b957e2b0c4bd8ac518b62ae20d7c351053a0bba0aac3d70b863e2c7da815505b606bc23185388517389c71d8e37012a38e2144ce9b1cde3a8404a8e9e836f07440db81b9007a0c6a0d6c3cb079a06b200ec01d0516232415e8a250512287a00ec379003a0a6c14543279b4e275a036c31b00d90c1e0e88411060d030617080c085eb0e0c16e8025006a03fc19042bd93262dec5b542a589aa40da14dc50f145d0a2e1458379003a28aa145cb6f16ca0a26282850d06f22882046c599011a0e9a140c31b030a0dca13bc61304a5072e16e8011012e0dcc17081ca84db085c093426b81de0dca04ac42508921f7c04a426985c20c82093c203024e3e82050c0a1054e0a940c28613066d0986113831c84bf04d43d590c4845b01cc80541eb9f7a032c0648127018d04ee38c870f170d049e093813a83d31a3c18441e591c23a3a0efc6bd06a902d605a832683b31b0c60441d7876228f20dac6010bf606d20dfd0a1016e02fc0128373030a06fa0e5c38303b207840be80112142072a061d0a1016e030a0e5c35506e506ce1ef83e30762138202fc05f049d05760fe81b28187030c0124009849a0aac0ae8385068e0a741a482dd0011052e0a582351035048e39586f10bfa016c155815d00f20f6c012831d1f1616040918105090a0ffa091c33b02461f0a0dfc2e706a906ee2ad868b05b500c6018841c836b1a3434482da835b0ce40c384fc813b027415e41ab8bca0b6a0a4c2ab02ba0e141538149069200d20d4c60d115504b613f812c83270efc418418982ea04fa0b2c3530d82015a0b1c5a502a50226180808882c3010c03f80b7081e10541ef8c3706121c0434784b91f69053614f805783a208b402b414389723ed425980b7061101a636c8068825b16645984129986e2ef2090c5991689039610480e481ef03dc012411987060c7c0f08147061e05f401d8010822f313440a41159036205c4018809095212ac37381c309dd029e18280a70049044e05b802481e70ce427e40ef831203ae0c28024818f074c80f406185c20d84063405f80c2017c01a40b3807e4472056c6ab06ba072a049c683197d020e3298da88013002419f406f801202ca008c009002101b6004814c80d700240a140698012267a02cc0090375013600480f2806f00243854035801207aa014c1fd0241008621e9064801f002410c86d70db217ec2e082da801310ac004400d8ad60fc2004c037006a045c0108009009a00a45e38bf300d21a440078093001a01bc12f8bca805301ac2398037005200d41ca8117004200240078571012616640d5841700da1a7407b808318a601646388c3f18ca19241eb80ad189d020e3ba803480db00dc2b88035001e024c08b81e903ca075c0ef816118ca185413b8680809b01b4007804d006a00a401c806f0ee5013601a804d0b32003a026c00d006a00a401b8093074e1f1439c806b18a6045c275804c80db00dc5e38c0b192a00d2026cc4f07ae319201bc00f009a00d401b806d20fe003a036c7c70e7a00a401a800f00de16645fd40299ada0084004806d01061a4408b800f00de0f5c6a08035001a33bc13589c91eee316441980930f9a00a2041c035022e003c2cc8021001215142a480691846020c0a7849309c102b62ec84250e0e1bd42a5800f0c6601bc31389250eee06fc3f1800b07e100d60568117006a339c007800d04d634a41eb8d1708562f7c0108009082e34dc0358d1b0e0e1bd42a580811a4218cc212862714d500d6056842b17be01ac68d81170042002467380351a52105c7c683d71a6e1a4468b800f001a165c037826b1a42174477984ea815b0084004811707b2104c0d64083804200243f4806d8b9a35a2035c021081a002202cc021001231742438c0080af148416d40538b46059201ac0210012124c24d8d28805316642b340218052008424f800d0602003c2398035188623346734035801a00a401084990602003c135836c805300a42b8805302ae003c0378021001a09ac035849700b20cb402b806d07ae020c625803518fd020e007802108e616644d990270f8e4454627406d801e00842398ba714ba2e5a02cc02100d6125c029800f001a09ac014857102ae015c02c8c4b174e166c4da83d70ef60a6c68b405980ae01ac029800f001a09ac014857102ae008423985991366409c3e28b970f0e0f5c02c8c4e80af1bd40eb802100d6125c17e8391090a1c0c0f2800d04620c7c014857100a6055c0a7847309aa211417b81a900fe2e9c02b8ba280d7003c2b8802108e614042a4854700d631940418d2911fa26cc01b80eb0f9e1d8408c819905fa3442035c053001a003c135802108e6166c81383b11a51014e2b8800f004211cc28085490a8e020c673859900a623f400680eb00d6044c6214053804211cc2b8800f0106339c2cc805300da409c621406d8042121467880ef00d70bf40108473001e020c67389b30f9e1d8401b914119c5) (ReplayFast.packedGroup 6 0xfe5c986f1016e03fa010c0fb01410026346868f0e021be400780b701b60374039803b04320c5c8008025006a3f9c004828114ae0084818867109c215a2018c0b30605007e02d881c8033012c7f381a68007000c02581a71fce008c0a9865505e2006200ec57f00464002007c01d07b201e426e8393215e003c00f8217007e17c4072880702fa03c417982fb0192033c018401f80f213741c990af001e0054033801f148e261c5768af513e61c4c08c841d102e0f9c4048ff715ce030c56b815f066a02468698af280f301e400e800f002a0f64048817d0096069c0438fe7083a073452b4091803a00541eb83d900f2135426c800f00ce306402581a715ae2b044c38aed155a3f9c211841d0e42057c60b852913e5021e0b0833a80f303f400a8103003a0f64007841d0846021c60c880700f2005428080010096069c0748ac115da3eac5568fe7174a305c52b835709ea06ba043c015020600741ec800f002a108c280841d0002019c068849309c23c5c043875a803b00741ea800f002a117c0488047013d02460238090806304141178577006105861918a99065225ea068c01f154a2bb4579898701a207dc0ce40f1860a0392018c42301e200c2098cac115e6261c0988ade80331c8c00c41558af2180a007c015001e42bc2f888cf01aa23a4800800506c20dac1c985ed02aa27320aed0bf14c905565228a4b010a28e2081c453019a069a007c0150206055407490f91f1616040074155802a23a47c580e8820705540e880150206197430085fb036a0b6c468824d034d040e00a80e9002a23a480080230205055600a81a700963f9c00a805282631c6c09840919d223a1c2d980908277032407f405ba1f2016c87b80cd057d003e300800e82630ccc606410183de0402091c71b0cdd038606480e0823f32ac175407b8d7a01ea08dc717027504660f9896a822f13440bf4109805a0ee2080c137095903fe35782f881fb0c6c41740f1883a100c061c5250845029e5378a73027e275a051c31d0d5e0b72048ce891d22372c0488e30814303fc01a407b85d20d3a00ec00107b50056008801500f6005e195820303d5004600888a9002a080c03e81ea802b40ac27c8011002e08fc7d6854f003a00541218166802b004400b823f003a153c27c83cf002a18dc5348fe100fe402414781a3098605a200ec9d5002f18dc00e8219002e01fc147816101c5005e00e88d5002e004408d8a4909f228ec4b483330142089c00e821900f2016c13b82f912ca03245f380148143007461b80a100fe005a050cc3721ee005a00ec52b044e046c27c8011115228ec4b48a4b149207d4199804b12ca291400a8119146e2ff400e408d837600da042c35d045100760148a3e802300740088fbf049e096446a8017003b01f40084019861a1b5c01b4011a056012c00840178ade0f7a008c259002218dc0718f89003240ec18d87ac802318dc00e89652076045c12c88cf0c76089c5348067003202341c1862100e601e400880a1049a170c00b80dd01b6103c85080bf061602dc0618035056e0094080875b01e20a24139828a802f170c046824d0c6e16042ba811700320c6c12c88cf14d218840be8807014602141ec83b10822101c4dd8973002d02161ed863714d2019c042841b014a0d4c05340f189923e6407880fd12f5029e1ed82b70e1a0c6c31b85ed14d209641ff848503ae13ec05384c91f32321c078828501fb06c455d40a7856e321c09190c10419028e403807303fa06dc19e8307005214a47c9884707b5028608485c4802301e40398637003a259481d8117044e29a404680fd049a06fc046807900e6045c135835702fa00441b982e104c1004600c831b011a0e0c0088029060a0a6c08f815d0a022e94637401d92ca40ec08b863b14d218dc046825900f2029c8008fe10046028409881af02d209648008fe10c6e02345348079004602840d78a570146045c0398383019a004400c831b119e1884626815507b20ec420880f3002f007400b8eca82ab106c0aa83db010b124c042884682e70cfc4bd40a382f23e4405182ef06a104c603c80730706400406680111fc240ec1138373053a0be2091cabf130a303456e411784b20712053c63700f201cc113808d189a029c06e80db016e0bd2053c17d100e0b94134832105b6215c17185e3014d04261eb8bf681fb0e0c18f81e1039605f200cc72b0c76184431b82590032132c07e80e31f1210543a9826481fb2754395863b04b2094c127408d8236012c046825912ca40ec31d8abf12f62a64561870d0e4a07dc1278ac5046a08b440d821113cd0236815808d06460dbc08d8731047e0e1c12c8cb106620b1464389e112ea05cc545408d86460dbc12c838702360d2415b823306d23eb476c86131fc218dc534811700460b543d68f8b00f216b40508a65021211cc262808d067e0db45e78354811b2e9428082590c6e045c3d68a6507b2008c7f0807901420b547e98fad0c260e1c31082bd1c5a38cc7178373068e023414e8123066e04c407e821521b226f215ec273192a3a12084c387056e0d24191833109c20af45d28fd7067e206c41182350f82278c0848aa8857b140415e83fd09f6119419b43698466046c1b780f1870e09641628c87152603c44f0423382360dbc1b4823286df0964116824f84b218dc00285a51029))) (q (q (ReplayFast.packedGroup 6 0x1aa053c093206d02860499170813f07bc0f8897a813b117428e90d880ff024c43340078b3a001a03cc6290b2e01e42b5800680ef005407b406b88723bdc1ea83d32009008e089809e8037006c025809c8037169400d82f306ce00540b180a080371694655801505ee006c0a9865d05e2034200ec5a519563e24021802305a605a42f286b906ce02bc1228247003a0b6a011c0150b4a008c3014047808e005c4aa4047821204544f8888b00fe01dc02389f500d608245c987a50de2278c80480e1017a0c22035c077008e042400a8115029e012c035817b0462090c06440478212434c4f3807f002a04544f880a713ee1c4c0a7806b0b22278c0238135023608044f6810709960d02084c01513e6273408f81090412043e06680e680ef00544f980a7022a27c4025844313d2043c06780772185047e16589e6823704544f882d105b2206c03387a90599029e08a801513e6012c85789e705962734332806b02f608c412180a6821327844e682c702110456025839312ca045204fc4c7078a25f404f843e822b27cc4f3806b05960bb44e64113878a1bcc38084c70529043e4f884b907ea27bc1fb888b002a27cc38e8017155a14ec4aa83b7078e27b40fb8fd710360454401844d10b627ac0cf89f4821300544f940fb802e402407d40e7802e0024073410383ee06740ad40ff802e03ee00480e281ef2b0400b8015091a2a92065c05d00be043403540c992aa27c44f188ab13e9031e55b84431581029e00b801513e627d44f18955035227c203ec63f158101ae03589e680830054020405b802e005402d407ba2562b1202fc017002a19b2020c04b15722b5c0bd82c9151500fe00b8015130e2bb45798bcd1581005e03e90a500fa080c00b830f02d5005e03e80168033005400c401789be080c00b80e7061e0324065826c802f080c073830f0196033c00b81fb0196032405340178346080c7a2801700f60dfc07380cb17261bbc2f886f1215e038c06380410276017c1328357072602a409e80150812104c27e84cd06c200fa053c585024d01ee101801701ed01ae18a89f280bb092c56b40518b2e189c0c989aa807f00fc053805d00d601ec42f8050814f029c42f89d680bb29dc4ee8a5314f2296c285805c81ef00547a281a681e31d9c4018ffd190a216a075ca4b0a26291205dc2670175035e06b83c880f7153403d40e9843a03da072c21b0355037600a88ec81b7024c09440d3829a059203cc02d02590076174801c800700240014021804210ec0a2807881a30b0404e81db1f09030e00487ae81730f1c30c84388143047c15d81db03bd01560c38054813f074c2fc409380fe01f400440838e4e3f7201fc139007d01b6095806c8017002c084407b82361c4c38e8b8880f3034c1a1407388a22ca433e8b7c807f0c9c537401b83a201ec1a682f1007d004e009801a80d727444ec89db00ba274a003c0070be5015619c84fe80930764052892e808f255419289e28077261455f83251545001e78d83aa8007000c00380e2806b1e6c0d340078416157420983e48007000c7de81d31ee1000e00a8047006a29143358a3f12d21994523871d0cd21a440248003010e00ec0fb8a4b17ba206c3fe88030a1e291c38e83e5074a120c23e8107021e055c0a8844b010636fc7868c7f148216cc2d884ae8007001c74880031e3901263358a3f03ee19945258bdd1036200c28780b903fe1cbc51b89cd0d46024c09a810d0cea290424183e1095d011e01d801500aa03f44298a491b6a291c74885c90b8e38c411180490efa1cf40238e8902e2293421e84071d25015601a8a4912d201545e48a4500c228e426e90af139a02b45254055802a291c6da8e910b920354024803b1c61012602480551cb62354743405b930a3d1c4c340479c623a0c13c8614807f076c161403b808e0f9201ac3e5008e1eba018c063097100860318438803b0d3c1a8829d01d5003e2c381548013002400e800f01ba3d0a00ec01d003f0054074401d8012003c06e8f43001e036c06e801521f200240d3804b03aa3be40268021003a003c06e80db002a069c02581d5000200241ed8047082a01ac0438034803b00c4158806e8013003c00483d507b201cc06e80db007605b400f8f41215e1bc4379843f002a019c02380050ac222a400e401f843200241ec803b02da003c06d80dd00e600541ea8067008e012c21f8f41215e1bc400e815d0ac100760258015001e007422f801e8077003c00a800907b2011c07e8415006b306400fc15d148d007606d80dd002a0e0c01d88e9016e0c2c01282f5006a00748008185054e3f9a004c03f001e01cc004801f21ee036c06e807906fe17c402682fb000a22a402d800e80f3003c00f8015034d007e06d80dd070a016400f403f801e01cc01d803f001e002406d80dd00e60e0c02c801500963be40d3405b8076044a004c00f00e6019c000800900f243dc00a80a90096069c02d8aad215e13741c985f10ac20d5c1b080051f12027c60c89f315ea2bb40c48ab0813f2f241948aa680f3003c06d80dd00760e14655801f01320094010800f003e026406a884501b6037400a803b00ce03a40188f8b06ae15fc0298149183204c2004c00f00e600ec0048015007e069a004c00f0076036c1c180d501ba005402580e903aa025c01080a3001200c202dcbe3130d) (ReplayFast.packedGroup 6 0x600490d3004600440048209071e42bc00c8001058e2a54547836b06c2011c0568a868003005c008801917c600241048f410de20e3c1ab90af004629245228a35149607dc1b58361008e28e4059817501d608443558a37010a205c0e480008023004400484f9148d0046004801f06c20024044801115e63d940138aa5040a3d847bc8af5008e2bb40f987190296261a013c00900c2007e00f804709ba002200fc015003e2bb4011c3930011007e00a8ab102ea002407f80a9215e2bd41ae813e80330354004c015002e069c00480a3003200d4011801f1582291c197802716d2011a013c01516f6199457a401f802a006400181a70556007c26a8040803f028c00f82cb000600642658a41026e1c7c00a80350046005c00481a7061e2da40238faf148628e40e68086803f28ec00b8009004e029413d846c8033028c00a81a7002e03f401a8023007e006438e8b910c5e007c06380d912c60edc0478aba803f005401a80230032028c00f8231172206a400b8009034e00fc5b481a3059628dc0b880f902cd006600b8009002a069c5b48047006a008c05181f7003e08c45608a4715e61c6c00c8aa5046a07b4064881b03323ec200cc015006a008c00b80fd0012069c5b4804715822dec57a8af301fe02a40d1801f00320ad407381e7049a02bc04c8ba5075215dc2f5850101e62b9a01fc015006a028c0d3801f01360934055803f01ca02be00a81cf03fa01f43a487a68157005c07e80a5804e3062051c017002a25ec4b482cb130d026e00a80350046007c118809b172222ac5e0409b948e2a941128af2806b005c00480150069000e00b80028133005c00480ff03461d242354027804e0062045c27104f63752044c08904b211a406140898e5e0bf47ae4081849202ba035d0ad06ca0302031c08101120a3a02ac0271fcd00060009078806703a4051401b8036233a017cfb1103621240914023948a2bb41658abe8043005c4c24001804608e40958021000209743c882a080430a8c11b802307ae08e2000c001046e00bc1544001846e0004011802105420c0402a84930472026c019823b0c9e12c4896823d00c6105c120405580020c0415082fd050e078c14c809b0b32055c23d819903b9000615082a300aa008c14b8283000208e202ac021046201542958f8880ab08c401082fd00aa026417b824100c608f452b80a50bd60634844840280c718a4070405584de09042cc80bb0c5220da019c479141e212a017c0f70047008c15482a10b32284439c87c513f603b408c402380420a84508841508121f54120812704790086010802319320972011c11504aa0084019853f0a7a00bc1208023053211ec08f83ae804708dc01782410542015411c802304761224010864f074a12c4896841c80ab09540108033023500be150802104aa14fc29e8599005e0a6423d8197099e26c2017c0210b32095420587dd0479008e12a802108f211543f987410fc220443e5887d048214fc29e83ef047a102c5048298804304a412a82a9013600840178299032e169c2a1853f0a8214f41da80231432227c5158a2907ea06b4559402387620a642d385430a82255c8189125047611dc5098023143900be202823d07de1f943c284110482026c2a1853d005e015450c81951faa078c17e825c80ab101402a80cf1fd9015620280d701720ed424d85a7013614fc2a0853d16be2dc4514893b00aa043432789b900c601aa017c49b0a7e1504818851f005e008c5ae8a27021a26dc26d8236805f1ba42a1853f038e07043728541142e2d0c08b8b4b021a06544d481e30282081c0c54021805e169c2a1853f0a8214f420285290a660ed44a18b5516e22984010402f831e095404d802f03720bf41b2825d025a049420387e5047a022c055412d84aa090420f8fd514ae1e0c8af826e82530954094812b85520f4c11b412984720aa41508a110fae1f5440987e1024a0fbc120823d080a0a6409482ff03c504a629f853d03361b2c28d41278fc20fb208dc11b1eb5049620383ef0479047e3e5819714fd046e7958a108233097408ac301013503861f68ee501c1044e2cb80051e2902d604990a48083044c020801515ae0b2c51f405d816a2c82020c11300ba005c00a80410486012c56b81151fce009c60c4041870e010208aca9d064a25fa02ec113070e005402e41139572035454540a183ee1fd440d88490e2e42e2006cdef1be600346f8406d814201b205ac0a101690236050808c80df0284037404d8142013201bc0a1006d006e141801a80eb07d403a407b84a201ea059c1191036212419686791dc1001612c811301660012089c113022a36c41318c10822b09f4608411384f6304205dcef10f0e02ea087c5d50c8904260498562800f176c00340f787a608e2027c5db009d032e00a80ca809f18b4003400d809e0032072c10f18d503862ce8f2081a3024c1f2405981420162013c015004d01b6092806c816b07f405a40c9865a097a042c1750e220df404288650c5a0abc39d406981261e6a029c41701f5009e04985a302a6014c10d802701c642840b481a308620bc2013c5a302a6199436c86d72062446400b85e5043601a401b808d01ca16fc0d9400b8b32002a006c08b004e00345d7400b80162dfa006c7d10e72013c212800d078102be0a3831880f300b403c406b880a)) (q (ReplayFast.packedGroup 6 0xc0028c18800f024c001800508d9000e00a8002800b024c002801501f610541ef80b7017a103c000816f001e0a3c2d283110062015414680db03d23ed2002c0930bf60014000832b06c604741498008800b001408480d0800b1b7c029808303a21b5c36c85a30bf6005c0258671011a1382001c00715da0e4c00e8af31582005c4c3833300062b5c0038aed003600041c98ac1003a2bcc06e8987066602d402383eb021a2bd400281a5002600442478033004a07a433a80f500162b7a00ec00715da05dc00dc00715da0e4c00c8aa5000e2bb41c98ac1064a006c001c4d10005006e0038aed07262b045528325029e02d40238ad7021a0014008848f025e03d400184d9098e0fac56f807315ea002e080851909d1001e003800b003a011c26e801b1581007600e85f1215e2bd41b080ad156100760038ac10036002e3358af2800f0074348800b003a007c4c3804b000200745608007064a2a943328af515ae008434290731f62206c3fe83891382008c35286ab08962ac423f87690195008e7d88819107e270410f86ab15ce2ac41708048803b005c579801b15822b5c4c381f70be242bc1ab8af502b21b4c55286ab00c22ac200dc387000e0ccc00c4007800e00741c38023008e144c57a850715ce008456b850103f21c8400c801b071a1ef41d8866301262bcc0d1863d08ba03c456f401b86ae217400d402380422b5c06e80288043144405a8046803f018c000401d870e03747d88ba50002206c1ab801b0ece00745528c4905c20b3c56f8081048600640578191020e0c0c11580ef0e9201ac03e401d803a005c4c3401d9f62206c3b380030f52000403a802f00ce2bcc146823121aa132c56f401b870e02d43d34019800e017a008c03d008a0036147800080170054048400780960004058817b001a024c6558055048e002c0038017215e0f3c1478093215e02d41188017002a16a416f81a31832130c4c38ac115e61e9c0f6400d8cca001e000901501260034008804b000202c40628055002a01a45b480471832001a008c09301aa003400b80e30152002c4c4867900963f9c148800102f608c405883cf16d225ec4c5804702e6027c10787bd0f7e1ee43d4876f0f66435418983451302070c4bc81a1138e1454286802112fe02744c1400d81260a94006801700d226144c582ab0082143c00090d312f607e400a89870e22002c0258fe7052205ec1228cab0126068c1878b6901c6011c0b980a9012e02f401280111302096c7d881811306206c0ba880312f206f422581828023005c4c28015130e004416b805a8023011c2ab873b056620644bc81070d6a0b9c082844f08ca260a006c66b0002012c0bd8245019a02c46558011001a07f4036809300b90036049804b000202c48698047195603347f3817b048a004400b81a50032082c00681cf008e0004025817b048e015414782fb01a601ec6194019809a016403880de80230aac0208001009602c402a809316d21e6c023810d21a62104006c01515da2b0457a807716f5002e000804b0162005c0058aa721a6003404980110f3600ea008c04b000202c40058aa70cca012c00080b11552153c023800b154e434c54c800d071200545528fe7052205ec12380551956004454b83731d561cea008c29f06950036049804b000202c40058aa70cca32ac0258001016205ec7f3824700162a9c8698a9915520d2c14785e9053e0bf40378a9706b63a02005c0d50126012c00080b1002e25dc8a48a99002a2a9438b817b048a033465582ed1546004454f896300ba2a6c0238443001600345ed40118096000405882ed1546005c4bb8a9903ea452400a8aa50e2e19dc050862f16d208840858047001b005c4bb835f021a2aa43388a9c8017012c00080b11546012c00080b116f62aa400a8aa502f6091c7f380550126002c09990b712c62a6c2218bdb14ea0d5c1ac802b152e0a7c04981a300ae2de2005c015154a080408184430a0e068c54d887f1541002636b801a800f2bb45608b7b15e9000e0018093051e024c1f2807f1b96001c20a8e92800f3a44744862f0126068c03f8dcb07ca005400380b514b2102457680a708260ae40f28ad6800f01fc6e58e911d1218bc04983e5002a2bd417e84131d021b2c74740059be60034002862f1bf100160048da3000e37ec1d2800104b218546ea8283000a37e2004c0071bf601e46fc4007800e37840058dc3002242846d1801d01160062003c0091baa001c6fd80111b46022c30a40078012375401c8006801300246d18df9002237ec1d28275000900260168009009e37ea004c00b1b86103c6f880951bde002c6e180091f11002e6fc800b0022007c6fd400b9b4609fc005401f812601e46d140059bda189c6ed85b5003e370c0028120803f376c2da8ded0c4e0014089811110620aac156883b1bc2043c889401b8db200da008c011001b00346f640118002096400880198c2a3752008c2591bf2166400d82831bb616d46f9862f0242173c6e1882d081e42847788df104263782006c00d1b460f646fa400d8762003431b8dfb1bf209fc0338df30c5e038c05f84130812000456b80471bee37c400485150bb201446f7400d9bf209fc20a84071b8600341e98df4801337d4049828f01c6010c1468df90656368c2e1806507a637b403c8dfb003a012c207814304ad) (ReplayFast.packedGroup 1 0x5800500020024001800702ae0c0442040018126000400c8ccb0be1002e049800c8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27180 : (runProg 6 (evenMask 217) (s27180,get4 s27180 0) p27180).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h72 h86 h88 h90 h92 h100 h102 h104 h116 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27180 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z788 79),Z5120,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,Z6104,Z1913,Z1913⟩,⟨(R u102 Z2796 102),Z7122,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u100 Z187 100),Z4104,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,Z5310,Z990,Z990⟩,⟨(R (R Z2160 u44 44) u58 58),Z6252,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 Z3049 127),(R (R Z7638 u44 44) u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4424,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5442,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨Z2348,(R Z6487 u92 92),Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z647 79),(R (R Z4946 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5864,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6654 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z5174,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1975 102),(R Z6143 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2859,(R Z7176 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z4176,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R (R Z5347 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2184,(R Z6282 u116 116),Z2184,Z2184⟩,⟨(R u122 Z3109 122),(R (R Z7715 u104 104) u116 116),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨Z492,Z4626,Z492,Z492⟩,⟨Z1393,Z5637,Z1393,Z1393⟩,⟨Z2377,(R Z6544 u104 104),Z2377,Z2377⟩,(R u63 Z3274 63)⟩,⟨⟨Z695,Z5010,Z695,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5984 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6704 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5202 u22 22) u86 86),Z941,Z941⟩,⟨Z2029,(R Z6186 u92 92),Z2029,Z2029⟩,⟨(R u49 Z2926 49),Z7246,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z300,Z4240,Z300,Z300⟩,⟨(R Z1180 u88 88),(R (R Z5370 u22 22) u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6342,Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R Z7815 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4692,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1465,Z5817,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6576 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3324⟩,⟨⟨(R u15 Z730 15),Z5048,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),Z6022,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6881 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z974,Z5263,Z974,Z974⟩,⟨Z2115,(R Z6214 u44 44),Z2115,Z2115⟩,⟨(R u122 Z3002 122),(R Z7357 u44 44),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R (R Z4286 u22 22) u86 86),(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1262 90),(R (R Z5406 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2291,Z6444,Z2291,Z2291⟩,(R u122 Z3222 122)⟩,⟨⟨Z606,Z4916,Z606,Z606⟩,⟨(R u90 Z1527 90),Z5840,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2504 u104 104),Z6622,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3420⟩,⟨⟨(R u79 Z751 79),(R (R Z5073 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6066,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u113 Z2727 113),(R Z7070 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 (R u72 Z792 72) 79),Z5134,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R u102 Z1957 102),Z6112,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2815 63),Z7133,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R Z5316 u22 22) u86 86),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u122 Z2168 122),Z6260,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3057 127),(R (R (R Z7668 u44 44) u92 92) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z460,Z4468,Z460,Z460⟩,⟨Z1344,Z5587,Z1344,Z1344⟩,⟨Z2354,Z6500,Z2354,Z2354⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z4950 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u24 Z1617 24),Z5872,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2535 113),Z6668,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z5179,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1981,(R Z6152 u44 44),Z1981,Z1981⟩,⟨(R u24 Z2872 24),(R Z7197 u44 44),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z247,(R (R Z4190 u22 22) u86 86),Z247,Z247⟩,⟨Z1075,(R (R Z5351 u22 22) u86 86),Z1075,Z1075⟩,⟨(R Z2210 u44 44),Z6298,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3127 63),(R Z7725 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z501 90),Z4653,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1402,Z5650,Z1402,Z1402⟩,⟨(R u102 Z2383 102),(R Z6552 u44 44),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3294 127)⟩,⟨⟨Z714,Z5031,Z714,Z714⟩,⟨(R (R Z1734 u36 36) u38 38),Z5994,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6759 u44 44),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z951,(R (R Z5206 u22 22) u86 86),Z951,Z951⟩,⟨(R (R (R Z2053 u8 8) u36 36) u38 38),Z6194,(R (R (R Z2053 u8 8) u36 36) u38 38),(R (R (R Z2053 u8 8) u36 36) u38 38)⟩,⟨(R u49 Z2932 49),(R (R Z7275 u104 104) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z4254 u22 22) u86 86),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u24 Z1191 24),(R (R Z5391 u22 22) u86 86),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2274,Z6412,Z2274,Z2274⟩,⟨Z3191,(R Z7835 u44 44),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z556 79),Z4708,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z5822,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6590 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3352⟩,⟨⟨(R u15 Z735 15),Z5053,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1798 100),Z6034,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2658,(R Z6941 u44 44),Z2658,Z2658⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3886,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z978,Z5287,Z978,Z978⟩,⟨Z2130,Z6220,Z2130,Z2130⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z7424 u92 92),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R (R Z4298 u22 22) u86 86),(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u90 Z1268 90),(R (R Z5410 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2302,(R Z6460 u92 92),Z2302,Z2302⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z615 u92 92),(R (R Z4921 u22 22) u86 86),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1536,Z5845,Z1536,Z1536⟩,⟨(R u49 Z2511 49),(R Z6632 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437⟩,⟨⟨(R u79 Z755 79),(R (R Z5080 u22 22) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1886,(R Z6074 u104 104),Z1886,Z1886⟩,⟨(R u113 Z2744 113),Z7103,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3745,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5144,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1967 102),(R Z6124 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2840 127),(R (R Z7153 u44 44) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4140,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1023,(R (R Z5324 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u122 Z2172 122),(R Z6267 u104 104),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3071,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z480 u26 26),Z4496,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1364,Z5597,Z1364,Z1364⟩,⟨Z2361,(R Z6516 u44 44),Z2361,Z2361⟩,(R u63 Z3266 63)⟩,⟨⟨Z677,Z4986,Z677,Z677⟩,⟨(R Z1656 u88 88),Z5956,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2539 113),(R Z6682 u44 44),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5187,Z917,Z917⟩,⟨Z2001,(R Z6160 u116 116),Z2001,Z2001⟩,⟨Z2880,(R (R Z7233 u44 44) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4196,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u24 Z1136 24),(R (R Z5360 u22 22) u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2217,Z6314,Z2217,Z2217⟩,⟨(R u63 Z3140 63),(R (R Z7751 u104 104) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4660,Z512,Z512⟩,⟨Z1412,Z5701,Z1412,Z1412⟩,⟨(R u102 Z2388 102),(R Z6559 u116 116),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3298 127)⟩,⟨⟨Z718,Z5038,Z718,Z718⟩,⟨(R u102 (R u100 Z1749 100) 102),(R Z6002 u104 104),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u49 Z2596 49),(R Z6776 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z965,Z5236,Z965,Z965⟩,⟨Z2095,Z6202,Z2095,Z2095⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7284 u44 44) u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4263 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),(R (R Z5397 u22 22) u86 86),(R u24 (R (R Z1205 u8 8) u22 22) 24),(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨(R u100 Z2279 100),Z6428,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3200 u58 58)⟩,⟨⟨Z568,Z4724,Z568,Z568⟩,⟨Z1496,Z5826,Z1496,Z1496⟩,⟨(R Z2475 u44 44),(R Z6602 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3372⟩,⟨⟨(R u79 Z743 79),Z5060,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z6042,Z1817,Z1817⟩,⟨(R Z2671 u36 36),(R Z7020 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3642⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4060 u22 22) u86 86),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z982 24),Z5295,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2135,Z6228,Z2135,Z2135⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z7448 u44 44),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4306 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1287,(R (R Z5414 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2319,(R Z6472 u92 92),Z2319,Z2319⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z619 15),Z4934,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u90 Z1545 90),Z5853,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2520 49),(R Z6639 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3458⟩,⟨⟨(R u15 Z761 15),(R (R Z5084 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1894 u38 38),(R Z6082 u44 44),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2775 u22 22),(R Z7110 u92 92),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5168,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6132,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2849 127),Z7159,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4164,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),(R (R Z5341 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u122 Z2178 122),(R Z6274 u44 44),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R (R Z3094 u44 44) u58 58),Z7693,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R Z484 u26 26),Z4542,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1388 u92 92),Z5626,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2370 u38 38),Z6538,(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u63 Z3270 63)⟩,⟨⟨Z690,Z4991,Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5966,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),Z6694,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R (R Z5196 u22 22) u86 86),Z936,Z936⟩,⟨(R Z2024 u104 104),Z6172,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7240,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z282 102),Z4224,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1171,(R (R Z5366 u22 22) u86 86),Z1171,Z1171⟩,⟨Z2236,Z6334,Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4676,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,⟨Z2397,Z6570,Z2397,Z2397⟩,Z3318⟩,⟨⟨Z722,Z5043,Z722,Z722⟩,⟨Z1782,(R Z6012 u44 44),Z1782,Z1782⟩,⟨(R u49 Z2608 49),(R (R Z6864 u44 44) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z5253,Z970,Z970⟩,⟨Z2108,(R Z6208 u104 104),Z2108,Z2108⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z7336 u92 92) u104 104),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4270 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1256 u26 26),(R (R Z5401 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u100 Z2285 100),Z6436,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u122 Z3214 122)⟩,⟨⟨(R Z587 u44 44),Z4909,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1503,Z5830,Z1503,Z1503⟩,⟨(R Z2479 u44 44),(R Z6612 u44 44),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3380⟩,⟨⟨(R u79 Z747 79),Z5067,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1859 100),(R Z6056 u92 92),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2706 49),Z7049,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u100 (R u72 Z180 72) 100),Z4090,(R u100 (R u72 Z180 72) 100),(R u100 (R u72 Z180 72) 100)⟩,⟨Z986,Z5303,Z986,Z986⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R (R Z7573 u44 44) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4320,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5431,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2343,(R Z6478 u92 92),Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z633 15),(R (R Z4940 u22 22) u86 86),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5857,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨(R u15 Z768 15),Z5090,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1901 102),(R Z6092 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7115 u92 92) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 (R u72 Z789 72) 79),Z5124,(R u79 (R u72 Z789 72) 79),(R u79 (R u72 Z789 72) 79)⟩,⟨Z1923,Z6106,Z1923,Z1923⟩,⟨(R Z2801 u86 86),(R Z7123 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z194,Z4108,Z194,Z194⟩,⟨Z999,Z5311,Z999,Z999⟩,⟨(R (R Z2162 u44 44) u58 58),Z6254,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u127 Z3050 127),(R (R Z7647 u44 44) u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4440,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5443,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2349,(R Z6488 u92 92),Z2349,Z2349⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z4947 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5865,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6656 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z5176,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6144 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2862,(R Z7183 u44 44),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z238 65),Z4180,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1071 u86 86),(R (R Z5348 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2189,(R Z6284 u116 116),Z2189,Z2189⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7716 u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u90 Z495 90),Z4628,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1399,Z5638,Z1399,Z1399⟩,⟨Z2378,Z6548,Z2378,Z2378⟩,(R u127 Z3291 127)⟩,⟨⟨Z696,Z5011,Z696,Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6736 u92 92),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z948,(R (R Z5203 u22 22) u86 86),Z948,Z948⟩,⟨Z2038,(R Z6188 u92 92),Z2038,Z2038⟩,⟨(R u49 Z2927 49),(R Z7252 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4242,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1181,(R (R Z5371 u22 22) u86 86),Z1181,Z1181⟩,⟨Z2269,(R Z6404 u92 92),Z2269,Z2269⟩,⟨(R u127 Z3166 127),(R (R (R Z7824 u44 44) u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5818,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6580,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3326⟩,⟨⟨(R u15 Z731 15),Z5049,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),Z6024,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),(R Z6889 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z975 24),Z5265,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2121,(R Z6215 u44 44),Z2121,Z2121⟩,⟨(R u122 Z3003 122),(R Z7359 u116 116),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4288 u22 22) u86 86),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1264 90),(R (R Z5407 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,(R Z6452 u92 92),Z2295,Z2295⟩,Z3227⟩,⟨⟨(R Z612 u92 92),Z4917,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1530,Z5842,Z1530,Z1530⟩,⟨(R Z2505 u104 104),Z6624,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3432⟩,⟨⟨(R u79 Z752 79),(R (R Z5075 u22 22) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6068,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u113 Z2732 113),(R Z7077 u44 44),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 (R u72 Z793 72) 79),Z5137,(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u102 Z1958 102),Z6118,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2826 63),Z7141,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4126 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5320 u22 22) u86 86),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2169,Z6262,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R (R (R Z7670 u92 92) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z463,Z4484,Z463,Z463⟩,⟨Z1349,Z5591,Z1349,Z1349⟩,⟨Z2355,(R Z6507 u104 104),Z2355,Z2355⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z4951 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u24 Z1624 24),(R Z5935 u44 44),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2536 113),(R Z6674 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z904 90),Z5183,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1983,Z6153,Z1983,Z1983⟩,⟨Z2873,(R Z7222 u44 44),Z2873,Z2873⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4191 u22 22) u86 86),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1129,(R (R Z5352 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2211 u44 44),(R Z6302 u92 92),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3128 63),(R Z7730 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4656,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1403,Z5651,Z1403,Z1403⟩,⟨Z2384,Z6556,Z2384,Z2384⟩,(R u127 Z3295 127)⟩,⟨⟨Z715,Z5033,Z715,Z715⟩,⟨(R (R Z1735 u36 36) u38 38),Z5996,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2577 113),(R Z6761 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z960,(R (R Z5207 u22 22) u86 86),Z960,Z960⟩,⟨Z2083,Z6196,Z2083,Z2083⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7276 u104 104),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z4256 u22 22) u86 86),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u24 Z1200 24),(R (R Z5393 u22 22) u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u100 Z2276 100),Z6414,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3197,(R (R Z7843 u44 44) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z557 79),Z4712,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5823,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6592 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3355⟩,⟨⟨(R u15 Z737 15),Z5056,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1799 100),Z6036,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R (R Z6977 u44 44) u92 92),Z2665,Z2665⟩,Z3637⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4052,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z979,Z5289,Z979,Z979⟩,⟨Z2131,(R Z6222 u116 116),Z2131,Z2131⟩,⟨(R u122 (R u90 Z3007 90) 122),(R (R Z7429 u44 44) u92 92),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z406,(R (R Z4300 u22 22) u86 86),Z406,Z406⟩,⟨Z1273,(R (R Z5411 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2312,(R Z6464 u92 92),Z2312,Z2312⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z616 u92 92),Z4924,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u90 Z1538 90),Z5846,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2514 49),(R (R Z6635 u44 44) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R u79 Z757 79),(R (R Z5081 u22 22) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1891,(R Z6075 u104 104),Z1891,Z1891⟩,⟨(R u113 Z2745 113),Z7105,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5165,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1968 102),Z6125,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2841 127),(R (R Z7155 u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1037,(R (R Z5325 u22 22) u86 86),Z1037,Z1037⟩,⟨(R u122 Z2174 122),(R Z6268 u104 104),(R u122 Z2174 122),(R u122 Z2174 122)⟩,⟨Z3080,(R (R Z7680 u44 44) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z481,Z4500,Z481,Z481⟩,⟨Z1366,Z5601,Z1366,Z1366⟩,⟨Z2364,(R Z6524 u116 116),Z2364,Z2364⟩,(R u63 Z3267 63)⟩,⟨⟨Z678,Z4987,Z678,Z678⟩,⟨(R (R Z1657 u88 88) u92 92),Z5960,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2540 113),(R Z6684 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,Z5189,Z922,Z922⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7235 u92 92) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z4204,(R (R (R Z273 u8 8) u22 22) u38 38),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1155,(R (R Z5361 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2223,(R Z6322 u104 104),Z2223,Z2223⟩,⟨(R u127 Z3151 127),(R Z7752 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4664,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1413,Z5704,Z1413,Z1413⟩,⟨(R u102 Z2389 102),(R Z6560 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3299 127)⟩,⟨⟨Z719,Z5039,Z719,Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z6003 u104 104),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2597 49),(R (R Z6822 u92 92) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z966,Z5243,Z966,Z966⟩,⟨Z2096,Z6204,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z7285 u44 44),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4264 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 (R (R Z1208 u8 8) u22 22) 24),(R (R Z5398 u22 22) u86 86),(R u24 (R (R Z1208 u8 8) u22 22) 24),(R u24 (R (R Z1208 u8 8) u22 22) 24)⟩,⟨Z2281,(R Z6430 u44 44),Z2281,Z2281⟩,Z3201⟩,⟨⟨Z576,Z4732,Z576,Z576⟩,⟨Z1497,Z5827,Z1497,Z1497⟩,⟨(R Z2476 u44 44),(R Z6603 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3375⟩,⟨⟨(R u79 Z744 79),Z5061,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1846 100),Z6050,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2673 u36 36),(R Z7029 u44 44),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),Z4064,(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R u24 Z983 24),Z5297,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨(R u122 Z3012 122),(R Z7450 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4308 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1319 90),(R (R Z5415 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2326,(R (R Z6473 u44 44) u92 92),Z2326,Z2326⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z620 15),Z4935,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1550 u86 86),Z5854,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2524 49),(R Z6640 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R u15 Z762 15),(R (R Z5085 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1896 u38 38),(R Z6084 u44 44),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7111 u92 92) u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5170,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6136,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z7163 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4168,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),(R (R Z5344 u22 22) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u122 Z2179 122),(R Z6276 u44 44),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3096 u44 44),(R Z7702 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4621,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1389 u92 92),Z5627,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2372 u38 38),Z6540,(R Z2372 u38 38),(R Z2372 u38 38)⟩,(R u63 Z3271 63)⟩,⟨⟨Z691,Z4997,Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5968,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),Z6696,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3813,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z937,(R (R Z5197 u22 22) u86 86),Z937,Z937⟩,⟨(R Z2025 u104 104),Z6174,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7241 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u72 Z284 72),Z4228,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1176 u88 88),(R (R Z5367 u22 22) u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2237,Z6336,Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R Z7761 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4678,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,Z5734,Z1452,Z1452⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,Z3319⟩,⟨⟨Z723,Z5044,Z723,Z723⟩,⟨Z1783,Z6016,Z1783,Z1783⟩,⟨(R u49 Z2610 49),(R (R Z6866 u104 104) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z971 24),Z5254,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2109,Z6210,Z2109,Z2109⟩,⟨(R u122 Z2997 122),(R (R Z7338 u44 44) u92 92),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4272 u22 22) u86 86),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1257 u26 26),(R (R Z5402 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u100 Z2286 100),(R Z6438 u116 116),(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u122 Z3215 122)⟩,⟨⟨(R Z588 u44 44),Z4910,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1504,Z5831,Z1504,Z1504⟩,⟨(R Z2501 u104 104),Z6616,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3412⟩,⟨⟨(R u79 Z748 79),Z5068,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6060,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u49 Z2707 49),(R Z7056 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4096,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 Z987 24),Z5304,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2154,(R Z6246 u92 92),Z2154,Z2154⟩,⟨(R u63 Z3035 63),(R Z7583 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1331 90),Z5432,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2344,(R Z6480 u92 92),Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4941 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5858,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6646 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨(R u79 Z785 79),Z5091,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 Z1905 102),Z6094,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z7116 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z790 79),Z5125,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1955 102),Z6108,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z7124,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z195 1),Z4112,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z5314 u22 22) u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u122 Z2165 122),Z6256,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u127 Z3051 127),(R (R Z7649 u92 92) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨Z2351,Z6494,Z2351,Z2351⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z4948 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5866,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6662 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z887 u22 22),Z5177,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1978,Z6148,Z1978,Z1978⟩,⟨(R u24 Z2866 24),(R Z7185 u116 116),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4184,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1072 u86 86),(R (R Z5349 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2203,Z6286,Z2203,Z2203⟩,⟨Z3124,Z7719,Z3124,Z3124⟩⟩,⟨⟨(R u90 Z497 90),Z4637,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1400,Z5640,Z1400,Z1400⟩,⟨(R u102 Z2379 102),(R Z6549 u44 44),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z697,Z5029,Z697,Z697⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R u113 Z2574 113),Z6748,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z949,(R (R Z5204 u22 22) u86 86),Z949,Z949⟩,⟨(R (R Z2051 u36 36) u38 38),Z6190,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2929 49),(R Z7267 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4244,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1187 24),(R (R Z5372 u22 22) u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u100 Z2270 100),Z6408,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3177,(R (R Z7825 u44 44) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5819,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6584 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3327⟩,⟨⟨(R u15 Z732 15),Z5050,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1796 100),Z6030,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2645 u116 116),(R Z6912 u44 44),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z976 24),Z5266,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2122,(R Z6216 u44 44),Z2122,Z2122⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z7389 u44 44) u116 116),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R (R Z4292 u22 22) u86 86),(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1265 90),(R (R Z5408 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R Z6454 u92 92),Z2300,Z2300⟩,(R u63 Z3235 63)⟩,⟨⟨Z613,Z4919,Z613,Z613⟩,⟨(R u90 Z1532 90),Z5843,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2509 49),(R Z6630 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3433⟩,⟨⟨(R u79 Z753 79),(R (R Z5076 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6070,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),Z7078,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z5140,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1959 102),Z6120,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),(R Z7147 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4128 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R Z5321 u22 22) u86 86),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨(R u122 Z2170 122),Z6264,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3062 127),(R (R Z7671 u92 92) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4488,Z472,Z472⟩,⟨Z1350,Z5595,Z1350,Z1350⟩,⟨Z2358,Z6512,Z2358,Z2358⟩,Z3264⟩,⟨⟨(R u79 Z660 79),Z4980,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1629,(R Z5942 u116 116),Z1629,Z1629⟩,⟨(R u113 Z2537 113),(R Z6676 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z905 90),Z5184,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1989,Z6156,Z1989,Z1989⟩,⟨(R u24 Z2875 24),(R Z7227 u92 92),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4192 u22 22) u86 86),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1130 24),(R (R Z5356 u22 22) u86 86),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2212 u44 44),Z6310,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3136 63),(R Z7743 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4657,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1404,Z5659,Z1404,Z1404⟩,⟨(R u102 Z2385 102),(R Z6557 u116 116),(R u102 Z2385 102),(R u102 Z2385 102)⟩,(R u127 Z3296 127)⟩,⟨⟨Z716,Z5036,Z716,Z716⟩,⟨(R Z1736 u36 36),Z5998,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,(R Z6767 u92 92),Z2594,Z2594⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z961,Z5209,Z961,Z961⟩,⟨Z2084,Z6198,Z2084,Z2084⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7278 u44 44),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z4261 u22 22) u86 86),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u24 (R (R Z1203 u8 8) u22 22) 24),(R (R Z5394 u22 22) u86 86),(R u24 (R (R Z1203 u8 8) u22 22) 24),(R u24 (R (R Z1203 u8 8) u22 22) 24)⟩,⟨(R u100 Z2277 100),Z6416,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3198 u58 58),(R (R Z7846 u44 44) u116 116),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z562,Z4716,Z562,Z562⟩,⟨Z1494,Z5824,Z1494,Z1494⟩,⟨Z2454,Z6594,Z2454,Z2454⟩,Z3357⟩,⟨⟨(R u15 Z741 15),(R (R Z5057 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z6038,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2668 u36 36),(R Z6996 u44 44),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3639⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4056,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,Z5293,Z980,Z980⟩,⟨Z2133,(R Z6224 u116 116),Z2133,Z2133⟩,⟨(R u122 Z3008 122),(R Z7439 u44 44),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4302 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R Z5412 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2313,(R (R Z6467 u92 92) u104 104),Z2313,Z2313⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z617 u92 92),Z4926,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u90 Z1539 90),Z5848,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2515 49),(R (R Z6636 u44 44) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨Z758,(R (R Z5082 u22 22) u86 86),Z758,Z758⟩,⟨(R Z1892 u38 38),(R Z6076 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2753,(R Z7108 u92 92),Z2753,Z2753⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5166,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1969 102),Z6128,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2846 127),(R Z7156 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R (R Z5326 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2175,Z6270,Z2175,Z2175⟩,⟨Z3089,(R (R Z7685 u92 92) u116 116),Z3089,Z3089⟩⟩,⟨⟨(R Z482 u26 26),Z4512,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1367,Z5603,Z1367,Z1367⟩,⟨Z2367,Z6534,Z2367,Z2367⟩,(R u63 Z3268 63)⟩,⟨⟨Z688,Z4989,Z688,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5962,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z6690 u116 116),Z2541,Z2541⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R (R Z5193 u22 22) u86 86),Z923,Z923⟩,⟨Z2003,Z6164,Z2003,Z2003⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7236 u92 92),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u72 Z275 72),Z4208,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1167,(R (R Z5362 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2229,(R Z6323 u104 104),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7754 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4672,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,Z5726,Z1414,Z1414⟩,⟨(R u102 Z2392 102),Z6562,(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3300 127)⟩,⟨⟨Z720,Z5041,Z720,Z720⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6004 u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2598 49),(R (R Z6824 u44 44) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z967,Z5244,Z967,Z967⟩,⟨Z2105,(R Z6206 u104 104),Z2105,Z2105⟩,⟨(R u122 Z2992 122),(R Z7290 u116 116),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4266 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,(R (R Z5399 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u100 Z2282 100),(R Z6432 u44 44),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R Z3203 u58 58)⟩,⟨⟨Z577,(R (R Z4905 u22 22) u86 86),Z577,Z577⟩,⟨Z1499,Z5828,Z1499,Z1499⟩,⟨(R Z2477 u44 44),Z6608,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3376⟩,⟨⟨(R u79 Z745 79),Z5062,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1848 100),Z6052,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2700,(R Z7041 u92 92),Z2700,Z2700⟩,Z3645⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,⟨Z984,Z5298,Z984,Z984⟩,⟨Z2141,Z6236,Z2141,Z2141⟩,⟨Z3018,(R (R Z7480 u44 44) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4310 u22 22) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R (R Z5416 u22 22) u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2329,(R (R Z6474 u44 44) u92 92),Z2329,Z2329⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z4937 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z5855,Z1553,Z1553⟩,⟨(R u113 Z2525 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3462⟩,⟨⟨(R u15 Z764 15),(R (R Z5086 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1899 102),Z6088,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7113 u44 44) u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5172,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6140,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2852 127),(R Z7165 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1063,(R (R Z5345 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u122 Z2181 122),Z6278,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R (R Z3097 u44 44) u58 58),Z7708,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u90 Z488 90),Z4622,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1390 u92 92),Z5635,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2375,(R Z6542 u104 104),Z2375,Z2375⟩,(R u63 Z3272 63)⟩,⟨⟨Z693,Z5007,Z693,Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5978,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6702 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z939,(R (R Z5200 u22 22) u86 86),Z939,Z939⟩,⟨(R Z2027 u104 104),Z6182,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7243 u44 44),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4232,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1177 u88 88),(R (R Z5368 u22 22) u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2238,(R Z6338 u116 116),Z2238,Z2238⟩,⟨(R u127 Z3163 127),(R Z7766 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4680,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1453,Z5738,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6574 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u15 Z726 15),Z5046,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1785,(R Z6018 u116 116),Z1785,Z1785⟩,⟨(R u113 Z2633 113),(R Z6867 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,Z5261,Z972,Z972⟩,⟨Z2110,Z6212,Z2110,Z2110⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R Z7340 u92 92) u116 116),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4282 u22 22) u86 86),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1259 u26 26),(R (R Z5404 u22 22) u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2287,(R Z6440 u116 116),Z2287,Z2287⟩,(R u122 Z3220 122)⟩,⟨⟨(R Z590 u44 44),Z4913,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z5838,Z1510,Z1510⟩,⟨(R Z2502 u104 104),(R Z6618 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3417⟩,⟨⟨(R u79 Z749 79),Z5069,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6062,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2713 49),(R Z7063 u44 44),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u100 (R u72 Z185 72) 100),Z4098,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R u24 Z988 24),Z5307,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z6248 u92 92),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u63 Z3037 63),(R Z7592 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5436,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2345,(R (R Z6482 u92 92) u116 116),Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4944 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5860,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6647 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5101,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R u102 Z1906 102),Z6096,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2791 102),Z7119,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3724,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z791 79),Z5126,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u102 Z1956 102),Z6110,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2814 63),(R Z7132 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z199 1),Z4116,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z5315 u22 22) u86 86),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2166,Z6258,Z2166,Z2166⟩,⟨(R u127 Z3056 127),(R (R Z7655 u44 44) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4456,Z459,Z459⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨Z2352,Z6496,Z2352,Z2352⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z4949 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z5870,Z1606,Z1606⟩,⟨(R u113 Z2534 113),(R Z6664 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u26 26),Z5178,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1980,(R Z6150 u44 44),Z1980,Z1980⟩,⟨Z2871,Z7191,Z2871,Z2871⟩⟩,⟨⟨Z244,Z4188,Z244,Z244⟩,⟨(R Z1074 u86 86),(R (R Z5350 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,Z6288,Z2204,Z2204⟩,⟨(R u63 Z3125 63),(R (R Z7724 u44 44) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4646,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1401,Z5643,Z1401,Z1401⟩,⟨(R u102 Z2382 102),(R Z6551 u44 44),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3293 127)⟩,⟨⟨Z705,Z5030,Z705,Z705⟩,⟨(R (R Z1733 u36 36) u38 38),Z5992,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6752 u92 92),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z950,(R (R Z5205 u22 22) u86 86),Z950,Z950⟩,⟨(R (R (R Z2052 u8 8) u36 36) u38 38),Z6192,(R (R (R Z2052 u8 8) u36 36) u38 38),(R (R (R Z2052 u8 8) u36 36) u38 38)⟩,⟨(R u49 Z2930 49),(R (R Z7273 u44 44) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z320 15),Z4252,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1189 24),(R (R Z5390 u22 22) u86 86),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u100 Z2273 100),Z6410,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3186,(R Z7833 u44 44),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z555 79),Z4704,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5820,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6588,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3351⟩,⟨⟨(R u15 Z734 15),Z5052,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1797 100),Z6032,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2652,(R Z6927 u44 44),Z2652,Z2652⟩,Z3633⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u24 Z977 24),Z5285,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2125,Z6218,Z2125,Z2125⟩,⟨(R u122 Z3005 122),(R Z7390 u44 44),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R (R Z4296 u22 22) u86 86),(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1267 90),(R (R Z5409 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2301,(R Z6456 u92 92),Z2301,Z2301⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z614 u92 92),Z4920,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u90 Z1533 90),Z5844,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2510 49),(R Z6631 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨(R u79 Z754 79),(R (R Z5077 u22 22) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z6072,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z7102 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5141,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1960 102),(R Z6122 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),Z7148,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4132,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R Z5323 u22 22) u86 86),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2171,(R Z6266 u104 104),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R (R Z7678 u44 44) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z474,Z4492,Z474,Z474⟩,⟨Z1362,Z5596,Z1362,Z1362⟩,⟨Z2360,(R Z6514 u44 44),Z2360,Z2360⟩,(R u63 Z3265 63)⟩,⟨⟨Z671,Z4984,Z671,Z671⟩,⟨(R (R Z1653 u88 88) u92 92),Z5954,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2538 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z913 u86 86),Z5186,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1990,(R Z6158 u116 116),Z1990,Z1990⟩,⟨(R u24 Z2878 24),(R Z7228 u92 92),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4194,(R (R (R Z271 u8 8) u22 22) u38 38),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R u24 Z1132 24),(R (R Z5359 u22 22) u86 86),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R Z2214 u44 44),Z6312,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3138 63),(R (R Z7749 u44 44) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z507,Z4658,Z507,Z507⟩,⟨Z1411,Z5693,Z1411,Z1411⟩,⟨Z2387,(R Z6558 u116 116),Z2387,Z2387⟩,(R u127 Z3297 127)⟩,⟨⟨Z717,Z5037,Z717,Z717⟩,⟨(R Z1737 u38 38),Z6000,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2595 49),Z6768,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z964,Z5219,Z964,Z964⟩,⟨Z2086,Z6200,Z2086,Z2086⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7283 u44 44),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z4262 u22 22) u86 86),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z5395 u22 22) u86 86),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2278,(R Z6422 u104 104),Z2278,Z2278⟩,(R Z3199 u58 58)⟩,⟨⟨Z565,Z4720,Z565,Z565⟩,⟨Z1495,Z5825,Z1495,Z1495⟩,⟨Z2468,Z6596,Z2468,Z2468⟩,Z3359⟩,⟨⟨(R u79 Z742 79),Z5058,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6040,Z1808,Z1808⟩,⟨(R Z2670 u36 36),(R Z6998 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4058 u22 22) u86 86),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z981 24),Z5294,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2134,Z6226,Z2134,Z2134⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z7441 u116 116),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4304 u22 22) u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z5413 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2318,(R (R Z6468 u92 92) u104 104),Z2318,Z2318⟩,(R u127 Z3248 127)⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨Z1542,Z5849,Z1542,Z1542⟩,⟨(R u49 Z2518 49),(R Z6638 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨(R u15 Z759 15),(R (R Z5083 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z6080,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2774 u38 38),(R Z7109 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z5167,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1970 102),Z6130,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2847 127),(R Z7158 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),(R (R Z5340 u22 22) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u122 Z2176 122),Z6272,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z7692 u44 44),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R Z483 u26 26),Z4522,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1387,Z5606,Z1387,Z1387⟩,⟨(R Z2369 u38 38),Z6536,(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3269 63)⟩,⟨⟨Z689,Z4990,Z689,Z689⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5964,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6692 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R (R Z5195 u22 22) u86 86),Z934,Z934⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7239,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4210,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1168,(R (R Z5365 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2235,(R Z6330 u44 44),Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R Z7759 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4674,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1416 u26 26),Z5727,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2394 102),Z6564,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3317⟩,⟨⟨Z721,Z5042,Z721,Z721⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u49 Z2606 49),(R (R Z6826 u92 92) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3874,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,Z5245,Z969,Z969⟩,⟨Z2107,(R Z6207 u104 104),Z2107,Z2107⟩,⟨(R u122 Z2994 122),(R Z7333 u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4268 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,(R (R Z5400 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u100 Z2283 100),Z6434,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R u122 Z3208 122)⟩,⟨⟨Z579,Z4908,Z579,Z579⟩,⟨Z1500,Z5829,Z1500,Z1500⟩,⟨Z2478,(R Z6610 u44 44),Z2478,Z2478⟩,Z3378⟩,⟨⟨(R u79 Z746 79),Z5066,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1853 100),(R Z6054 u92 92),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2705 49),(R Z7048 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4076,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z985,Z5299,Z985,Z985⟩,⟨Z2143,Z6242,Z2143,Z2143⟩,⟨(R u63 Z3024 63),(R Z7481 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4312 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5417 u22 22) u86 86),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2342,(R (R Z6476 u44 44) u92 92),Z2342,Z2342⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z4939 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5856,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R u15 Z765 15),(R (R Z5087 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1900 102),(R Z6090 u116 116),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7114 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,Z5173,Z864,Z864⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6142 u104 104),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2855,(R Z7170 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1064,(R (R Z5346 u22 22) u86 86),Z1064,Z1064⟩,⟨(R u122 Z2182 122),Z6280,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3100 122),(R Z7709 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u90 Z491 90),Z4624,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1392 u92 92),Z5636,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2376 102),(R Z6543 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3273 63)⟩,⟨⟨Z694,Z5008,Z694,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5980,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6703 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R (R Z5201 u22 22) u86 86),Z940,Z940⟩,⟨(R Z2028 u104 104),Z6184,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,(R Z7245 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4236,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1179 u88 88),(R (R Z5369 u22 22) u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2240,(R Z6340 u116 116),Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R Z7794 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4684,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1454,Z5749,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3322⟩,⟨⟨(R u15 Z727 15),Z5047,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),(R Z6020 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),(R (R Z6875 u44 44) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z973,Z5262,Z973,Z973⟩,⟨Z2112,(R Z6213 u44 44),Z2112,Z2112⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z7348 u44 44),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R Z4284 u22 22) u86 86),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R Z1260 u26 26),(R (R Z5405 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2288 100),Z6442,(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u122 Z3221 122)⟩,⟨⟨(R Z591 u44 44),Z4914,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1516,Z5839,Z1516,Z1516⟩,⟨Z2503,(R Z6620 u116 116),Z2503,Z2503⟩,Z3418⟩,⟨⟨(R u79 Z750 79),Z5070,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6064,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z7066,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),Z4100,(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u24 Z989 24),Z5309,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6250,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3045 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4340,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u122 (R u90 Z1333 90) 122),Z5439,(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2347,(R (R Z6484 u92 92) u116 116),Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z4945 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5863,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),(R Z6648 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3491⟩,⟨⟨(R u79 Z787 79),Z5115,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,⟨(R u102 Z2793 102),Z7120,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27180 ok27180)
