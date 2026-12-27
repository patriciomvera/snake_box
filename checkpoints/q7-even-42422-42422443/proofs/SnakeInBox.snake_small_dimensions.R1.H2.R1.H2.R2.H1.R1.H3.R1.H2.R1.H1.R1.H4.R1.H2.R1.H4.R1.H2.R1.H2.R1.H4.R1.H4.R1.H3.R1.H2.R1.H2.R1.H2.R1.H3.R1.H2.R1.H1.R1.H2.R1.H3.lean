import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s32312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 909820588183650346) (lf 90117)) (node (lf 30239724216359) (lf 1135023662652096536) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463941) (lf 8265123246295321624660) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 666607517815701512) (lf 16040714415) (lf 16040714415))) (node (node (lf 1138699) (lf 119859854393368) (lf 14496268336) (lf 1138699)) (node (lf 1062944631225090188) (lf 9150566931048665137180) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 860277698713649172) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 666609716033650700) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 138550008840227) (lf 1098993765584617552) (lf 12013723795)) (node (lf 1098981675118133396) (lf 9150666016837537234984) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 778327) (lf 1004418176765280294) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1098959680723877908) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1080983768276009050) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 7822257252446690033710) (lf 16980091037) (lf 16980091037)) (node (lf 7449927719) (lf 107764957970500) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 8707664933691781955620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3514795) (lf 7748542331546732412970) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8855193845887406506012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 9150666047623862812768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255348851) (lf 8707628889501600137224) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206980094170578948) (lf 864780749122306076) (lf 1098976173398556722) (lf 1206980094170578948)) (node (lf 131403384938639) (lf 1008900885806055464) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 105013293219860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615731) (lf 76971988353036) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 1116988376039227438) (lf 10537312389) (lf 10537312389)) (node (lf 16711606441) (lf 954863188104085558) (lf 16711606441) (lf 16711606441)) (node (lf 843877) (lf 105014769713194) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 7305793440084505690132) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 756690501989793816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288176160) (lf 8855301946572114755638) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925227) (lf 122610043633734) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 891802891542118436) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630683653) (lf 3506545) (lf 1098976173398310960) (lf 4630683653)) (node (lf 92919873962120) (lf 7084333436405832597532) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438020455122562727954) (lf 105012487651336) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9224480056519836713138) (lf 8707664918298619166728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 783718705078321192) (lf 1098981670956695612) (lf 10537246853)) (node (lf 11289668611578869858322) (lf 7084387486198430908456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1117015867454570708) (lf 860285396368900132) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727732084829) (lf 118756651794444) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13745439023113) (lf 878307492936286266) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 981890283426496576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 14967046192) (lf 1892547) (lf 1892547)) (node (lf 9482761497348356702400) (lf 972892978165727252) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2214830105) (lf 95669054717976) (lf 2214830105) (lf 2214830105)) (node (lf 15369674949) (lf 9298140900131284402234) (lf 15369674949) (lf 15369674949)) (node (lf 13429788193594314408036) (lf 14966030416) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 108857020432432) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 8043645193033766928412) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1744981) (lf 860278797688422412) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 9002893888271801679880) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805682313) (lf 105564660326464) (lf 1098986069003206724) (lf 10805682313)) (node (lf 2007219) (lf 8265069178910537269288) (lf 2007219) (lf 2007219)) (node (lf 1126021967331803290) (lf 1062954526426628132) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224653501) (lf 765693303735009300) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698111123) (lf 1116999922857476160) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 1117009267364134996) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 1099000916571226162) (lf 7315693605) (lf 7315693605)) (node (lf 3277077) (lf 7453250307880231714852) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 1135002771930857496) (lf 417827) (lf 417827)) (node (lf 5436399625) (lf 9298167925027583557696) (lf 5436399625) (lf 5436399625)) (node (lf 15906676909) (lf 134155385634932) (lf 15906676909) (lf 15906676909)) (node (lf 3244363) (lf 9002857875967457067046) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 90119) (lf 3359067) (lf 1098971775351783466) (lf 90119)) (node (lf 56628540137479) (lf 1080987063388209176) (lf 56628540137479) (lf 56628540137479)) (node (lf 15839346884) (lf 9150593983432754987092) (lf 15839346884) (lf 15839346884)) (node (lf 7584194609) (lf 738665108900970504) (lf 7584194609) (lf 7584194609))) (node (node (lf 2885902347) (lf 131948912074776) (lf 134148203970608) (lf 2885902347)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 1004396185324437524) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 9002677717688710758412) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 129749620588624) (lf 14161436819)) (node (lf 11437260579116744491030) (lf 837765199745728558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827031) (lf 122606687322150) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 801722102901522452) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 1080987066810892384) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 7822284274044454305838) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 122610043617348) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 846766895268331556) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3260771) (lf 9002920928561263624234) (lf 1597579)) (node (lf 2751782949) (lf 819749700650844188) (lf 2751782949) (lf 2751782949)) (node (lf 1071978770998050958) (lf 105014367084580) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255332435) (lf 891787497708060680) (lf 8255332435) (lf 8255332435))) (node (node (lf 147336437276676) (lf 963859940924637212) (lf 972885284268572732) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 6715398561528040243240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804250415303) (lf 122610043224084) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 846753701128798220) (lf 8255135803) (lf 8255135803))) (node (node (lf 954848892909928580) (lf 864791194952532022) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328237224) (lf 1116992774689718326) (lf 136352328237224) (lf 136352328237224)) (node (lf 876647) (lf 105015977410608) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 882786896999645204) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 981870486713761816) (lf 1564833) (lf 1564833)) (node (lf 1597507) (lf 8855364996966898057270) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1062972120894373958) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 945846087204864036) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 103359462211632) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 9297942725255005323292) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 118211795902611) (lf 891817738707189768) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 7453331357280361742344) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301723143) (lf 981891932425502760) (lf 1098997068951617596) (lf 5301723143)) (node (lf 12550856883) (lf 8264979106917989695528) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007638) (lf 1004410480049553444) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727329366109) (lf 738671708118220820) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1261025489527668744) (lf 1116999922454822970) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227824150619963546) (lf 1135012670757371968) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925283) (lf 134153237332016) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 1062930883168403476) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 113261241024536) (lf 6509830169) (lf 6509830169)) (node (lf 47834057990151) (lf 7822347334334842257472) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868452) (lf 134155384815696) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473729) (lf 891803990382477350) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 1062958370958917680) (lf 13355786375)) (node (lf 103915460059301) (lf 9298023790048298139676) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327135158341) (lf 860290892316508172) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 118756383260680) (lf 16980549861) (lf 16980549861))) (node (node (lf 10738581644) (lf 116561320181844) (lf 1062968272469459012) (lf 10738581644)) (node (lf 16443138213) (lf 8265096200508301541416) (lf 16443138213) (lf 16443138213)) (node (lf 53332555816989) (lf 105014500917286) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606975676) (lf 765693305882492948) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8043618171440365453450) (lf 1080977173353726030) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 1080981569856733270) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 909832140706365500) (lf 16443613413) (lf 16443613413)) (node (lf 3424537) (lf 846766893926055972) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 864793387331960856) (lf 1466531) (lf 1466531)) (node (lf 565257) (lf 8855392031758801862734) (lf 565257) (lf 565257)) (node (lf 7584211047) (lf 1099008064269221996) (lf 7584211047) (lf 7584211047)) (node (lf 3359055) (lf 8707745999584586399782) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 7231970447087142141994) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 774711505353768988) (lf 96218610196615) (lf 96218610196615)) (node (lf 129755929673868) (lf 9298276022413756923988) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991998988336) (lf 738665111853760520) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 11476770955) (lf 756694358065217564) (lf 882803388868755506) (lf 11476770955)) (node (lf 25841409253391) (lf 783720904437121064) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098997070630109332) (lf 1004400583371014164) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693423836756623476) (lf 738667310071709708) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 15944596496389) (lf 864786790463569966) (lf 1098997070428012626) (lf 15944596496389)) (node (lf 12282290327) (lf 963865989312331822) (lf 12282290327) (lf 12282290327)) (node (lf 12986944728738600452128) (lf 122606955397162) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023615) (lf 7231970434992514236436) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413228684) (lf 1135030262339436640) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581247) (lf 8855392014166615818286) (lf 1581247) (lf 1581247)) (node (lf 843817) (lf 1062972120760156228) (lf 843817) (lf 843817)) (node (lf 3227943) (lf 9002857874867945439268) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3178861) (lf 118758665060394) (lf 872488965)) (node (lf 26940786647049) (lf 954857689472204828) (lf 26940786647049) (lf 26940786647049)) (node (lf 7583965263) (lf 14497079391) (lf 7583965263) (lf 7583965263)) (node (lf 16846332147) (lf 1062924286098276360) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293049483) (lf 1008895937198424092) (lf 972886383780216892) (lf 95118293049483)) (node (lf 62126769446953) (lf 8264925063722461151272) (lf 62126769446953) (lf 62126769446953)) (node (lf 8191327264458147414166) (lf 1062972117538930708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 972885281047347212) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 954865387127341114) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 108864469516336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 94569274605592) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 8855446061760190873654) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 118760813355082) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 1098968476817162276) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 1062952873400696880) (lf 13221601413)) (node (lf 129204361732267) (lf 8855256896282189807644) (lf 129204361732267) (lf 129204361732267)) (node (lf 133605361377491) (lf 1004418174752014344) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250566740) (lf 846751502910849032) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1433743) (lf 1116999921246863400) (lf 972886384317087812) (lf 1433743)) (node (lf 16308986035) (lf 7600923341861002149928) (lf 16308986035) (lf 16308986035)) (node (lf 67626072694859) (lf 1004413778584485924) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 747678905225494548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 954868685058244672) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1008919577772163150) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 1004410480989077554) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 6936723459416915230756) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 123156845821976) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 8043735284817523802176) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 1062964973599031378) (lf 15906726061) (lf 15906726061)) (node (lf 3178821) (lf 6936777503711955402790) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 107212852920344) (lf 1098989367538040880) (lf 13355901063)) (node (lf 130304812884139) (lf 9298086840443081441308) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995510293) (lf 1004411577950584844) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 9002956938666584981512) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 123156845821987) (lf 1062958370958999622) (lf 3422724115)) (node (lf 2007229) (lf 8265105207707556298792) (lf 2007229) (lf 2007229)) (node (lf 68725987057749) (lf 1004406082137194534) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 846758097833033748) (lf 1056891) (lf 1056891))) (node (node (lf 33537319477269) (lf 1008922875703066708) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953559213) (lf 1135026964408533082) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 105015977672764) (lf 16443547813) (lf 16443547813)) (node (lf 3375389) (lf 90165322580004) (lf 3375389) (lf 3375389))) (node (node (lf 10773348921001831055364) (lf 963875879145439256) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12175328513094792527882) (lf 8265123242996786741326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 630578720796672008) (lf 16175194347) (lf 16175194347)) (node (lf 3293521) (lf 91265639776294) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7453367404769078444074) (lf 1335429)) (node (lf 6715398561535624495238) (lf 7600815248872875294748) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028331806791) (lf 9150593986731289870426) (lf 61028331806791) (lf 61028331806791)) (node (lf 140753663541484) (lf 765686706665242632) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 878297595318222876) (lf 945853783786258482) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 927836092513239080) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003847) (lf 882810540257738772) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114393) (lf 882782497342357516) (lf 16712114393) (lf 16712114393))) (node (node (lf 10182981046450943836164) (lf 981880387217866798) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499305) (lf 1135002775152721966) (lf 1499305) (lf 1499305)) (node (lf 140752589668568) (lf 1004411579963850794) (lf 140752589668568) (lf 140752589668568)) (node (lf 2105473) (lf 7748479269057321205780) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 1135039058432458864) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 9150593962542034059310) (lf 1581121) (lf 1581121)) (node (lf 8121098281) (lf 1004413780866187334) (lf 8121098281) (lf 8121098281)) (node (lf 3260715) (lf 972885282657959972) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 945853783786012720) (lf 1409392645)) (node (lf 11342766245) (lf 1080958479038808092) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 860277697908342792) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 801715505831755784) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155205) (lf 1134996726765027356) (lf 945859281344397372) (lf 1155205)) (node (lf 1369155863667154984) (lf 8264961092519480180776) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 123709622509781) (lf 1004393987374891044) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846250171) (lf 118756651696140) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1135009372222488634) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 14965932080) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 118757188567060) (lf 17249018081) (lf 17249018081))) (node (node (lf 1564815) (lf 1008898681950502936) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 8855301948771138011194) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 122609640030288) (lf 16846250155) (lf 16846250155)) (node (lf 3522871) (lf 1098968476817260580) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3187075) (lf 945863679390810160) (lf 1105927)) (node (lf 102816082649227) (lf 8855274910680699322396) (lf 102816082649227) (lf 102816082649227)) (node (lf 8043744303020015894674) (lf 860268902083624972) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 882780299124572168) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 100067102187574) (lf 945863679390908484) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 8855301938875533361192) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855771) (lf 118760074936356) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 747678907372978196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465914) (lf 963886880033259604) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 827461) (lf 105015306485810) (lf 827461) (lf 827461)) (node (lf 3293453) (lf 8707610890496253411364) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 864786790262095896) (lf 1335331) (lf 1335331)) (node (lf 5436399685) (lf 9298113881832055013440) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091565) (lf 14967046236) (lf 139104396091565) (lf 139104396091565)) (node (lf 3342661) (lf 7453331373773036159014) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2751668233) (lf 107214061027352) (lf 129749620490288) (lf 2751668233)) (node (lf 130303739076749) (lf 9150539909450900865052) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 122610043158540) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986667575) (lf 666609713886167052) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 131952939393136) (lf 1062960569982255178) (lf 10134659219)) (node (lf 12684927125) (lf 9150566937645734903848) (lf 12684927125) (lf 12684927125)) (node (lf 12839492374438441811996) (lf 909832139229970470) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138689183988937637950) (lf 945837291111579668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1135024764781297750) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472877) (lf 1117024660526923888) (lf 139101174472877) (lf 139101174472877)) (node (lf 909415) (lf 891820491177246788) (lf 909415) (lf 909415)) (node (lf 3359007) (lf 1062939679261065252) (lf 3359007) (lf 3359007))) (node (node (lf 15369314469) (lf 1008919572671741976) (lf 15369314469) (lf 15369314469)) (node (lf 13893197963) (lf 9298167932724164952142) (lf 13893197963) (lf 13893197963)) (node (lf 16040943823) (lf 6567707497755597504520) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 118758396624934) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 93463857463338) (lf 155653)) (node (lf 30239724199943) (lf 1135024762163740696) (lf 30239724199943) (lf 30239724199943)) (node (lf 13624713357) (lf 8855419056655101018196) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 8707529810309797806088) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885787659) (lf 123158389325848) (lf 129756868476976) (lf 2885787659)) (node (lf 1062952877763674252) (lf 9298140883638609985564) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470319253) (lf 1004392886789505044) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 7748299120674179547148) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 138550009159804) (lf 14496268368) (lf 14161207443)) (node (lf 1499191) (lf 9298239969427482083368) (lf 1499191) (lf 1499191)) (node (lf 778319) (lf 118760074952742) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7231925398996240449556) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186389) (lf 1117012567442522202) (lf 103914386186389) (lf 103914386186389)) (node (lf 139100905906333) (lf 8855274920576303972398) (lf 139100905906333) (lf 139100905906333)) (node (lf 16040911047) (lf 122608700489796) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 9002812838871671652388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3539297) (lf 972888581595545642) (lf 1597575)) (node (lf 1384489) (lf 9150341751067296202780) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 9298240000213807661152) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 801715503818473480) (lf 7852679251) (lf 7852679251))) (node (node (lf 147335430619140) (lf 878307490923020316) (lf 9003074055346641010738) (lf 147335430619140)) (node (lf 855780147877691534) (lf 1080958479844114472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 122605479264276) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615723) (lf 1062926485121531916) (lf 8389615723) (lf 8389615723))) (node (node (lf 117108525670533) (lf 1116999921649516590) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581225) (lf 963870387358842934) (lf 1581225) (lf 1581225)) (node (lf 876645) (lf 122606955757610) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7453367392674450538516) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 94568469200920) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705503264) (lf 9150449851752004452406) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315742795) (lf 108864469696582) (lf 7315742795) (lf 7315742795)) (node (lf 3178801) (lf 972886382169604132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 882808885621522480) (lf 4630814725)) (node (lf 1400875) (lf 7822203199355556839452) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222074355730) (lf 860285394489851912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 9002812823478508863496) (lf 2007157) (lf 2007157))) (node (node (lf 11611119757) (lf 819747502097350696) (lf 945859282015502396) (lf 11611119757)) (node (lf 11289920815357227327522) (lf 7600896320263237877800) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123159866687700) (lf 1004400584444756004) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727732019261) (lf 738671705970737172) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1261025489527685140) (lf 963877535123947578) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7010609527555859234970) (lf 1008911881190768704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892515) (lf 12818546736) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 9002956945263654748180) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 100067101294616) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276495052932) (lf 9298167921729048674362) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639371844329750628) (lf 129755190755408) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375425) (lf 801731996492890150) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 945864778902454320) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 8265006121918684200988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995625029) (lf 1004393985764278284) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 891787498379329544) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87970460827784) (lf 107215270019136) (lf 972892981386952772) (lf 87970460827784)) (node (lf 12685041813) (lf 8855364989270316662824) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 1098983323445657636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 6567806583544469602324) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 1135023665873649748) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 882810542942093372) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 765702101975515172) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 864791188308672536) (lf 1351843) (lf 1351843)) (node (lf 581641) (lf 9150666030031676768320) (lf 581641) (lf 581641)) (node (lf 16980484269) (lf 129755190755420) (lf 16980484269) (lf 16980484269)) (node (lf 3260747) (lf 7305793449980110340134) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 6936777505910978658346) (lf 155655)) (node (lf 88859811120685952419553314) (lf 1135030259721961496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13557596300) (lf 9298167936022699835476) (lf 13557596300) (lf 13557596300)) (node (lf 70926084186193) (lf 6936714436824497684488) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5033517067) (lf 131954482479128) (lf 1099008059235991600) (lf 5033517067)) (node (lf 26941189349415) (lf 9150666010240467468316) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704470204565) (lf 105013292957716) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 6125057699778824273932) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 878301994572759086) (lf 134148203970640) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 864786797510000686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827023) (lf 1062954526560845862) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 6936696433977169445004) (lf 1080987068958376032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516155) (lf 8265006131814288850990) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 107758314094655) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 972880884611383332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3309923) (lf 118758664962090) (lf 1597587)) (node (lf 26940786663433) (lf 837764099160358940) (lf 26940786663433) (lf 26940786663433)) (node (lf 1071978770998018190) (lf 122606687084582) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332403) (lf 74772159791112) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 882808887232200764) (lf 10537246859)) (node (lf 35737416622121) (lf 6862972514117985091624) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311441649815) (lf 105013293318164) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 972880883000770572) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 954863187500105782) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135007173199233078) (lf 1531963) (lf 1531963)) (node (lf 942183) (lf 103360468844592) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 9002893894868871446548) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 1008892084880637976) (lf 1826977) (lf 1826977)) (node (lf 565315) (lf 9298086854736732602422) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1099000917913403462) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 118758262308900) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 945859281344233520) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 6863008536317934354460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605361361107) (lf 1004411577682149384) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 846751502105542664) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 1080956280485314600) (lf 1062952873400959036) (lf 5301985295)) (node (lf 12282388627) (lf 8855274917277769089064) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007636) (lf 891817740586237988) (lf 136354476007636) (lf 136354476007636)) (node (lf 68727329366077) (lf 738671708923527188) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 954876382243618894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 134155384815664) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1098959680724238356) (lf 3285391) (lf 3285391))) (node (node (lf 6510092321) (lf 116559775957016) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 8265069192104676802624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 118761350226002) (lf 16175177963) (lf 16175177963)) (node (lf 3506497) (lf 91264834207782) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 1098987168514752560) (lf 11208351879)) (node (lf 95119232770189) (lf 8043708243428550230044) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 882810539720867852) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 74772965359624) (lf 16980549845) (lf 16980549845))) (node (node (lf 10738581640) (lf 117660831809622) (lf 1098997069488488516) (lf 10738581640)) (node (lf 16443138197) (lf 8855392010868080934952) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606910140) (lf 765693306687799316) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1286173) (lf 1117005970372755534) (lf 1286173) (lf 1286173)) (node (lf 103916399599773) (lf 1117010366875762774) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676933) (lf 122608163618876) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 882795691481890852) (lf 3490073) (lf 3490073))) (node (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 663561) (lf 8265105228598277226574) (lf 663561) (lf 663561)) (node (lf 7584211023) (lf 1099008066416705644) (lf 7584211023) (lf 7584211023)) (node (lf 3440975) (lf 9002893904764476096550) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 7453331375972059414570) (lf 1106053)) (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 15839297676) (lf 8855446079352376918102) (lf 15839297676) (lf 15839297676)) (node (lf 140753663541484) (lf 8707601867903835865096) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624254603) (lf 94568940011548) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 61026049810471) (lf 819749701456150568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1098995421161226388) (lf 846758098034458644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130805) (lf 8707601870102859120652) (lf 16712130805) (lf 16712130805))) (node (node (lf 46731190542357) (lf 927837191689322542) (lf 134154915053660) (lf 46731190542357)) (node (lf 16577388711) (lf 1008901985586118702) (lf 16577388711) (lf 16577388711)) (node (lf 12987084341976450695200) (lf 860290894329774122) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 7305757411287486660628) (lf 1958111) (lf 1958111))) (node (node (lf 846763051944411276) (lf 1135030264486920288) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564859) (lf 9150539919346505515054) (lf 1564859) (lf 1564859)) (node (lf 925797) (lf 1098986074036666436) (lf 925797) (lf 925797)) (node (lf 3162411) (lf 7305793448880598712356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 846774590507466800) (lf 1409359877)) (node (lf 3288670245) (lf 963864888726962204) (lf 3288670245) (lf 3288670245)) (node (lf 62128917192783) (lf 12818571356) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662547) (lf 1098953083654111240) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988683) (lf 1008913529384468508) (lf 909830484191166524) (lf 11610988683)) (node (lf 1369129474381430824) (lf 9150368779262130241576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076798002144061571222) (lf 1098983322371915796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 882782498953134092) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 1008906383028650038) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949035) (lf 1008908582655885370) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 122608834625584) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 909808493958610964) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 783718697226534936) (lf 1826971) (lf 1826971)) (node (lf 1614019) (lf 9298167919530025418806) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 122610043666506) (lf 16040943819) (lf 16040943819)) (node (lf 3359031) (lf 8707809048879858073636) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 1098981670956531760) (lf 11074183301)) (node (lf 102815948431499) (lf 9297978754052024352796) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410953375891) (lf 118760074706952) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320661) (lf 8707709954294892953608) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1695887) (lf 1134999476013858856) (lf 891820484533469252) (lf 1695887)) (node (lf 16308920467) (lf 7822284270745919422504) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357961242) (lf 105014366961700) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 6567788569145960087572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 963877535526600768) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860061) (lf 1080977171810222158) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 891817741525762098) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 7231871364596804927524) (lf 3178765) (lf 3178765))) (node (node (lf 1581217) (lf 131952938975256) (lf 1581217) (lf 1581217)) (node (lf 1035941177349128326) (lf 8265096213702441074752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 1098993770618060882) (lf 16175177957) (lf 16175177957)) (node (lf 3227973) (lf 8707664934791293583398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13356032135) (lf 11544059928) (lf 115454224498736) (lf 13356032135)) (node (lf 130303739125901) (lf 8043735265026314502172) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045589) (lf 909832137485139980) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 1062924286098636808) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 123156846370912) (lf 1098987168514834502) (lf 5570207763)) (node (lf 1351829) (lf 8855401018067335692328) (lf 1351829) (lf 1351829)) (node (lf 53332555767837) (lf 882810541465698342) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 882786895388868628) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1008923977362178134) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559197) (lf 1080987067414872160) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 1062954528037240892) (lf 15369543845) (lf 15369543845)) (node (lf 3391773) (lf 945846087204601892) (lf 3391773) (lf 3391773))) (node (node (lf 1315106069256880132) (lf 1008911876090232856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328519691862294538) (lf 8855419053356566134862) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 8707493781512778776584) (lf 16175194343) (lf 16175194343)) (node (lf 3162451) (lf 1062940778772955174) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 882798990822244394) (lf 1597573)) (node (lf 8486322024707362447522) (lf 7822176177757792567324) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 61028197556295) (lf 9298167939321234718810) (lf 61028197556295) (lf 61028197556295)) (node (lf 17181843694) (lf 7231889363602151653384) (lf 17181843694) (lf 17181843694))) (node (node (lf 13624500363) (lf 819744752848519196) (lf 118759201833010) (lf 13624500363)) (node (lf 96218744414351) (lf 954857690277511208) (lf 96218744414351) (lf 96218744414351)) (node (lf 47834326425623) (lf 1004410478975811604) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018073) (lf 891789696731316236) (lf 17249018073) (lf 17249018073))) (node (node (lf 10537312403) (lf 1008901984982138926) (lf 10537312403) (lf 10537312403)) (node (lf 2039991) (lf 837769597792239670) (lf 2039991) (lf 2039991)) (node (lf 123709958062240) (lf 909832139498405930) (lf 123709958062240) (lf 123709958062240)) (node (lf 8658067577) (lf 972880883537641492) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 1135039060579942512) (lf 221207) (lf 221207)) (node (lf 11806208975238779502624) (lf 9298239972726016966702) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 925737) (lf 108864469598278) (lf 925737) (lf 925737)) (node (lf 3309867) (lf 882795693092667428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 118759201587248) (lf 2483134469)) (node (lf 92919941079177) (lf 1116987276057837596) (lf 92919941079177) (lf 92919941079177)) (node (lf 63228026216531) (lf 1004392885984198664) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315731) (lf 7748434226463977652232) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611119757) (lf 1135014318951071772) (lf 118759872921660) (lf 11611119757)) (node (lf 1466419) (lf 8855256902879259574312) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 860280998322323492) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846119099) (lf 76971988615180) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1116999922186387510) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 927847087897952320) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 115461539381296) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 81370035126292) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826959) (lf 1080956277062172696) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 9150449853951027707962) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 14497079376) (lf 15772246187) (lf 15772246187)) (node (lf 3359035) (lf 9003074047650059616292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3219847) (lf 118760409694256) (lf 2617319431)) (node (lf 129205167055019) (lf 9150422815860589019164) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1004384090159480844) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 972885280778911752) (lf 16443662549) (lf 16443662549))) (node (node (lf 13892706439) (lf 107214598930486) (lf 118760409792580) (lf 13892706439)) (node (lf 1548467) (lf 9150449844055423057960) (lf 1548467) (lf 1548467)) (node (lf 1126021967331868874) (lf 122610043355172) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245805) (lf 7748380189865518874644) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 1423205656064114716) (lf 981901278542774356) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 827429) (lf 118760075051058) (lf 827429) (lf 827429)) (node (lf 3326221) (lf 9002758795676143108132) (lf 3326221) (lf 3326221))) (node (node (lf 303139) (lf 1008901980485435416) (lf 303139) (lf 303139)) (node (lf 581701) (lf 9298122889031309770816) (lf 581701) (lf 581701)) (node (lf 16175177901) (lf 129756869156972) (lf 16175177901) (lf 16175177901)) (node (lf 3162439) (lf 846767994779959334) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11342520455) (lf 107214597963800) (lf 134148203872304) (lf 11342520455)) (node (lf 130304812884109) (lf 9298113862040845713436) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771155) (lf 105012756447244) (lf 134704738771155) (lf 134704738771155)) (node (lf 16712130803) (lf 6567707499954620760076) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 131954482970736) (lf 1098989367538090058) (lf 10403094675)) (node (lf 16443220133) (lf 8855446054063609479208) (lf 16443220133) (lf 16443220133)) (node (lf 1826911) (lf 1004413778718703654) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 118757188304916) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 1135024766928781398) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 1135039059036438640) (lf 139101174472861) (lf 139101174472861)) (node (lf 974951) (lf 1004411581708681284) (lf 974951) (lf 974951)) (node (lf 3440927) (lf 1098968476816900132) (lf 3440927) (lf 3440927))) (node (node (lf 15369347237) (lf 1080977167783411736) (lf 15369347237) (lf 15369347237)) (node (lf 15772377291) (lf 9150666037728258162766) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 6936642379230459625480) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 9003074048749571244070) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3490135) (lf 118758664699946) (lf 286725)) (node (lf 56628540203047) (lf 1008926169741606936) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463885) (lf 9298140914424935563348) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 9002677715489687502856) (lf 1974385) (lf 1974385))) (node (node (lf 5033271307) (lf 131948911812632) (lf 134154915053616) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 8855446047466539712540) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 134704738771141) (lf 860278798225293332) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 972858892767887372) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 138550008840259) (lf 129756868477008) (lf 12013756563)) (node (lf 30239992635415) (lf 9298275998224501112872) (lf 30239992635415) (lf 30239992635415)) (node (lf 1843423) (lf 122610043371558) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7305712375291212873748) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 1135026963804553306) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401632412) (lf 9297996778346138517550) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911015) (lf 945863686705791044) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 7231970443788607258660) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3162467) (lf 909820589391822890) (lf 1204363)) (node (lf 26940786663461) (lf 9297915703657241051164) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 9298276029010826690656) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 846751500763267080) (lf 7852679219) (lf 7852679219))) (node (node (lf 147336437276682) (lf 927848736091652124) (lf 7305793462074738245692) (lf 147336437276682)) (node (lf 1071961176664260774) (lf 1116987276863143976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 1004418175557320724) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295474325) (lf 1135002774548742190) (lf 14295474325) (lf 14295474325)) (node (lf 2040001) (lf 1008906383632629814) (lf 2040001) (lf 2040001)) (node (lf 942181) (lf 1062972119015325738) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 882786896194338836) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 864776894657298456) (lf 1319063) (lf 1319063)) (node (lf 12953559201) (lf 9298023804341949300790) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 122608834805830) (lf 7315742763) (lf 7315742763)) (node (lf 3244337) (lf 8707755005684329529380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3178869) (lf 891816085010481200) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 8855220867485170778140) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 120410953392339) (lf 882810539452432392) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867109) (lf 7231970428395444469768) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 864783498371137576) (lf 118759873019964) (lf 1171471)) (node (lf 11289920813158002606098) (lf 7822257249148155150376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1117015867454570708) (lf 860290893927120932) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 70926889558125) (lf 6936714443421567451156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1261021641035644936) (lf 981891933633462330) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227824150620029098) (lf 1080969475228827712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990891) (lf 129755190755376) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 118757188665364) (lf 3187075) (lf 3187075))) (node (node (lf 6509830173) (lf 102266124582936) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 9298239979323086733370) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868458) (lf 129757338239056) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408193) (lf 846767993437683750) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 118760543928368) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 8855301932278463594524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327672045651) (lf 860280996711710732) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 972886380290555912) (lf 16712114405) (lf 16712114405))) (node (node (lf 87970460827784) (lf 113261241720910) (lf 945863680062013508) (lf 87970460827784)) (node (lf 16443220147) (lf 9150512894450206359592) (lf 16443220147) (lf 16443220147)) (node (lf 53332555817045) (lf 1099000915631702052) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975724) (lf 7231889370199221420052) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 1135014321366990912) (lf 14698111115) (lf 14698111115)) (node (lf 12685107373) (lf 981902378054402134) (lf 12685107373) (lf 12685107373)) (node (lf 7852564517) (lf 1004410481660166204) (lf 7852564517) (lf 7852564517)) (node (lf 3326229) (lf 8707628904894762926116) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 1080963973643681816) (lf 1368227) (lf 1368227)) (node (lf 663621) (lf 9298239982621621616704) (lf 663621) (lf 663621)) (node (lf 9298240007368016167084) (lf 134153237332060) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293515) (lf 882796791798988838) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 7453286339975785627690) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1117024657037197336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 9150666041026793046100) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129722499121) (lf 738665111048454152) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9597722763) (lf 136352529055768) (lf 846774591849726002) (lf 9597722763)) (node (lf 26941189316623) (lf 9298239962830412316700) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098997070630109380) (lf 122605479002132) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 738667307924226060) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1099008059235991632) (lf 1220629)) (node (lf 11437512784544503480342) (lf 927837192293302318) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843297) (lf 1098983323579875366) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 972875385979420692) (lf 2023663) (lf 2023663))) (node (node (lf 720662262378037388) (lf 1117015863829921888) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 1108016365720617126) (lf 107764958068804) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162407) (lf 846766896073637924) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 93464663031850) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 864785696924631068) (lf 3288670247) (lf 3288670247)) (node (lf 8781650092016033906830) (lf 107764958093380) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 118756382998536) (lf 7718199347) (lf 7718199347))) (node (node (lf 11610988683) (lf 981874339434151964) (lf 8707746011679214305340) (lf 11610988683)) (node (lf 62125695688745) (lf 7084333443002902364200) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164807) (lf 122605479362580) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 846753701934104588) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910035) (lf 963877534855512118) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 864793394579767354) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 107764957872176) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 891794095449096212) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1080949679992307736) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 8855392018564662329398) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 111063492853834) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 90166128148516) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 118759872757808) (lf 10000375941)) (node (lf 102816082665643) (lf 7084369465202851627036) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 105012487913480) (lf 120410819158163) (lf 120410819158163)) (node (lf 13724918087124272316500) (lf 7748479262460251439112) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171595) (lf 1080971124227833896) (lf 9003074060844199149628) (lf 1171595)) (node (lf 16308953267) (lf 9150422822457658785832) (lf 16308953267) (lf 16308953267)) (node (lf 1794139) (lf 1004411579561197604) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 8707601874500905631764) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378259) (lf 927847087293972544) (lf 1946378259) (lf 1946378259)) (node (lf 1548349) (lf 963883581498376270) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 1004406082942500914) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9003074038853966594068) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 117659287601176) (lf 1319069) (lf 1319069)) (node (lf 127008023109831) (lf 8855365002464456196160) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 122610043732050) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 118758396264486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 95668450910254) (lf 111056043720752) (lf 13355835527)) (node (lf 130303739125925) (lf 8265069172313467502620) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158293) (lf 1004410478438940684) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 1062924286098538504) (lf 16443547861) (lf 16443547861))) (node (node (lf 10738565256) (lf 119858311487578) (lf 118760544010310) (lf 10738565256)) (node (lf 1548453) (lf 9150539916047970631720) (lf 1548453) (lf 1548453)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703804) (lf 9002776801278559600660) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 1008926174841929818) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676901) (lf 118760075132988) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 891802890870849572) (lf 3522841) (lf 3522841))) (node (node (lf 1315073083908046852) (lf 1135009369000722456) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1477224662940811272) (lf 8855401038958056620110) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3457359) (lf 891803991053746214) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 846770193803214890) (lf 1138821)) (node (lf 100617059360903) (lf 6862945485923151052828) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 9298239994716249522262) (lf 1695823) (lf 1695823)) (node (lf 140753663541484) (lf 9002749773083725561864) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476787339) (lf 107213927710748) (lf 909824987438334002) (lf 11476787339)) (node (lf 61026049810447) (lf 837764099965665320) (lf 61026049810447) (lf 61026049810447)) (node (lf 1098997070629994644) (lf 860290892853379092) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16712130777) (lf 7453250294686092181516) (lf 16712130777) (lf 16712130777))) (node (node (lf 10182728842672787832836) (lf 954858789453594670) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1080959579624177710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 882810541734133802) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 7453331363877431509012) (lf 1958079) (lf 1958079))) (node (node (lf 846764701413179532) (lf 1117024659922944112) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1564855) (lf 9298113871936450363438) (lf 1564855) (lf 1564855)) (node (lf 991333) (lf 1099000917779185732) (lf 991333) (lf 991333)) (node (lf 3195179) (lf 882795692287361060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483101701) (lf 3260781) (lf 882803388063301680) (lf 2483101701)) (node (lf 2751766537) (lf 981879287236476956) (lf 2751766537) (lf 2751766537)) (node (lf 7584096337) (lf 1004379691844468744) (lf 7584096337) (lf 7584096337)) (node (lf 16443662515) (lf 6936777487219280986120) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 1080953531236483100) (lf 972888582803505212) (lf 10537246853)) (node (lf 11216124835161333678120) (lf 9297942731852075089960) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 9076798002144061472918) (lf 1099000914557960212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 9002893890470824935436) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1080966176693944378) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 111063492804656) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 909808494763917332) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 864783491727163416) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787)) (node (lf 3424567) (lf 1062968270321975332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 891820483057057840) (lf 13221666949)) (node (lf 129205167038635) (lf 7084387479601361141788) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092909203) (lf 122610043125768) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114419) (lf 9002857859474782650376) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 95669055676462) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 102816619585683) (lf 7896071247040891846696) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357895706) (lf 945860936114782244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 6936723450620822208532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85232590957988797898440714) (lf 981891934036115520) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311901) (lf 1117005968829251662) (lf 68723839311901) (lf 68723839311901)) (node (lf 893029) (lf 1004411580500721714) (lf 893029) (lf 893029)) (node (lf 3244301) (lf 747687703466000420) (lf 3244301) (lf 3244301))) (node (node (lf 1843361) (lf 136350985551896) (lf 1843361) (lf 1843361)) (node (lf 1035945575395639430) (lf 8855392024062220468288) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 1099000918718709842) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 9002812839971183280166) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7305658333200028598407) (lf 13087637528) (lf 14496170032) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 8265096193911231774748) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135043605) (lf 105012756348940) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 1098953083654471688) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 123156845822019) (lf 945866977925791818) (lf 3422773267)) (node (lf 2007205) (lf 9298122875837170237480) (lf 2007205) (lf 2007205)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007735) (lf 909808493555744788) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 1080981569252753494) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980123837) (lf 1117015864433901664) (lf 16980123837) (lf 16980123837)) (node (lf 1099008066820014244) (lf 1062972120223285308) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490077) (lf 118758262046756) (lf 3490077) (lf 3490077))) (node (node (lf 11611218085) (lf 1080969471201902616) (lf 11611218085) (lf 11611218085)) (node (lf 14698537163) (lf 9150566958536455831630) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 9002641686692668473352) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 1098969576328790054) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 7453376411968333201450) (lf 1138823)) (node (lf 8486285992611741450374) (lf 8043537106642709839900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 43435743043599) (lf 9298239996915272777818) (lf 43435743043599) (lf 43435743043599)) (node (lf 17181843692) (lf 7453250292487068925960) (lf 17181843692) (lf 17181843692))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 97862709542962) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 963864889532268584) (lf 131403384971431) (lf 131403384971431)) (node (lf 12617996332616565440534) (lf 1004411578487455764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153058410315284696) (lf 76971183046668) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108525670547) (lf 1008913530592428078) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953510057) (lf 864791195556511798) (lf 12953510057) (lf 12953510057)) (node (lf 140752589668512) (lf 105014769614890) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067569) (lf 846758099980615700) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 1135043456478969976) (lf 221199) (lf 221199)) (node (lf 11806492703664705601584) (lf 9298276001523035996206) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 991273) (lf 122608834707526) (lf 991273) (lf 991273)) (node (lf 3326251) (lf 8707745998485074772004) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3457393) (lf 97862709297200) (lf 4630618117)) (node (lf 11342766217) (lf 1135001674567352348) (lf 11342766217) (lf 11342766217)) (node (lf 50033618214931) (lf 860278797419986952) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315699) (lf 972875385174114312) (lf 16846315699) (lf 16846315699))) (node (node (lf 1286285) (lf 94569275613224) (lf 103360267681852) (lf 1286285)) (node (lf 32439284424723) (lf 9150404808059149271080) (lf 32439284424723) (lf 32439284424723)) (node (lf 136904298930391) (lf 105014366699556) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298289549712696230074) (lf 1062926485121794060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1135007172595253302) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 954868685662224448) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 122609640030256) (lf 1925351) (lf 1925351)) (node (lf 17248952513) (lf 1062930883168305172) (lf 17248952513) (lf 17248952513))) (node (node (lf 8191210140627507527822) (lf 1116985074618007576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5704818693) (lf 9298023806540972556346) (lf 5704818693) (lf 5704818693)) (node (lf 1941613) (lf 14967046224) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 765703199339659302) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 3391869) (lf 107758314094640) (lf 2617368583)) (node (lf 129205167022219) (lf 9297996768450533867548) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206032956583854226) (lf 860277698176778252) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 882780299929878536) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892968591) (lf 102266125443130) (lf 107758314192964) (lf 13892968591)) (node (lf 1466533) (lf 9298023796645367906344) (lf 1466533) (lf 1466533)) (node (lf 999919527894007962) (lf 105014367060004) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067180221) (lf 8707610881700160389140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 1008922876307046484) (lf 12953559227) (lf 12953559227)) (node (lf 7852630117) (lf 122610043469874) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 765702099828031524) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 1080959575597105176) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 8855446067257749012544) (lf 4765294601) (lf 4765294601)) (node (lf 16980484325) (lf 129757339123820) (lf 16980484325) (lf 16980484325)) (node (lf 3457353) (lf 972880884745601062) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11342520453) (lf 107214866432024) (lf 115454895603760) (lf 11342520453)) (node (lf 846771849111306380) (lf 8265123215508996046876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530389) (lf 1062954524816015372) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 136350985904248) (lf 118761349333072) (lf 12013707411)) (node (lf 16443220117) (lf 9150593959243499175976) (lf 16443220117) (lf 16443220117)) (node (lf 794719) (lf 122606687223846) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 81370034864148) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 1008926174237950042) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12684992669) (lf 1135043457082949752) (lf 12684992669) (lf 12684992669)) (node (lf 843847) (lf 909834889686761540) (lf 843847) (lf 843847)) (node (lf 3490079) (lf 7231925407792333471780) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 1135020364117164056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698504331) (lf 9298239990318203011150) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 7231790284410349322248) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 846770192460939306) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3539287) (lf 93464662769706) (lf 548869)) (node (lf 56628003266567) (lf 1135026961187029016) (lf 56628003266567) (lf 56628003266567)) (node (lf 15906414733) (lf 8855446078252865290324) (lf 15906414733) (lf 15906414733)) (node (lf 7584194641) (lf 6125057697579801018376) (lf 7584194641) (lf 7584194641))) (node (node (lf 2885804043) (lf 131952334995480) (lf 129749620588592) (lf 2885804043)) (node (lf 1062952877763625100) (lf 9150593952646429409308) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119311307415701) (lf 860280997248581652) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 666609716838957068) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 138551552737404) (lf 134154915053648) (lf 14161240211)) (node (lf 65424633258023) (lf 819750801236213806) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 105014501277734) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7453286327881157722132) (lf 2056431) (lf 2056431))) (node (node (lf 103914654638229) (lf 1135026965952036954) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564735) (lf 7600923345159537033262) (lf 1564735) (lf 1564735)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 7453331372673524531236) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335435) (lf 3228003) (lf 8707773023381373927466) (lf 1335435)) (node (lf 22542605918217) (lf 783720903631814684) (lf 22542605918217) (lf 22542605918217)) (node (lf 999912930287337614) (lf 9298276037806919712880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896947) (lf 882780298319101960) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206980094170578948) (lf 954852741669879836) (lf 882808886426894396) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 1135001675372658728) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748119) (lf 118760074805268) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389615675) (lf 9002812825677532119052) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 1135014320159031342) (lf 14295408773) (lf 14295408773)) (node (lf 2039977) (lf 1080963977670688822) (lf 2039977) (lf 2039977)) (node (lf 827459) (lf 105015306240048) (lf 827459) (lf 827459)) (node (lf 8658034753) (lf 972885281584218132) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 954848888546885656) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 8265069186607118663734) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8255266891) (lf 1062958376529264710) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 909817290051633188) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 909830483788398640) (lf 10000343173)) (node (lf 10994736881380318601250) (lf 9150368772665060474908) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 133605092925651) (lf 1004410478170505224) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 7305757404690416893960) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723147) (lf 981877088682983464) (lf 1062968271932588092) (lf 5301723147)) (node (lf 11289920815357025861650) (lf 7896044225443127574568) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354006221012) (lf 882810541331480612) (lf 136354006221012) (lf 136354006221012)) (node (lf 70926889492541) (lf 7231862348601457147924) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1261025489527685128) (lf 1008913531397734458) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029082) (lf 1116998272247857216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925315) (lf 129757338239024) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1098997066267262996) (lf 3219847) (lf 3219847))) (node (node (lf 4362346521) (lf 105564659515416) (lf 4362346521) (lf 4362346521)) (node (lf 5839118407) (lf 9298276008120105762874) (lf 5839118407) (lf 5839118407)) (node (lf 1639378441399517284) (lf 134153237332048) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440961) (lf 882796790993518630) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 108857825738800) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 9150449837458353291292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 860285394758287372) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 8707754990291166740488) (lf 16712114389) (lf 16712114389))) (node (node (lf 9530605704) (lf 116559776604244) (lf 118760409890884) (lf 9530605704)) (node (lf 12013838485) (lf 8043735271623384268840) (lf 12013838485) (lf 12013838485)) (node (lf 68725987057755) (lf 860280998456541222) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 7453250299084138692628) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 1008923975818674262) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1004411581171810364) (lf 6778560549) (lf 6778560549)) (node (lf 3375385) (lf 801730896981262372) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 1135007169977434136) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 9298276011418640646208) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 134155384815708) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 7748515307749944885286) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3490139) (lf 9002812842170206535722) (lf 286739)) (node (lf 100617059377319) (lf 1135039055815114776) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839346828) (lf 9298239993616737894484) (lf 15839346828) (lf 15839346828)) (node (lf 7583965233) (lf 972867688592605192) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403029131) (lf 138551552344088) (lf 7453367409167124955186) (lf 10403029131)) (node (lf 61026184060967) (lf 9298275991627431346204) (lf 61026184060967) (lf 61026184060967)) (node (lf 972894631594852500) (lf 860285395295158292) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8658034805) (lf 6936714439023520940044) (lf 8658034805) (lf 8658034805))) (node (node (lf 15944596496403) (lf 864786796906020910) (lf 118761349414994) (lf 15944596496403)) (node (lf 12282388647) (lf 954858790057574446) (lf 12282388647) (lf 12282388647)) (node (lf 12987084341976450695248) (lf 1099000915765919782) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2023647) (lf 801722103706828820) (lf 2023647) (lf 2023647))) (node (node (lf 846764701413228692) (lf 1117015865977405536) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 516143) (lf 8855364992568851546158) (lf 516143) (lf 516143)) (node (lf 991335) (lf 1062957277017636932) (lf 991335) (lf 991335)) (node (lf 3211559) (lf 8707709969688055742500) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3211625) (lf 1062942977796210730) (lf 1089541)) (node (lf 2751782921) (lf 927836091707932700) (lf 2751782921) (lf 2751782921)) (node (lf 6510223439) (lf 122608834625599) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 74772965097480) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155211) (lf 981891931620196380) (lf 891816085681651772) (lf 1155211)) (node (lf 62126769446959) (lf 7822203205952626606120) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076798002144061571270) (lf 1062954525352886292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 882782498147827724) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910023) (lf 981884785264377910) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232299) (lf 927843789363068986) (lf 67624059232299) (lf 67624059232299)) (node (lf 876611) (lf 122608700391472) (lf 876611) (lf 876611)) (node (lf 17249050873) (lf 891794096254402580) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1134992876326060056) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 8265123229802647207990) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 1004418179181199434) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 1062939679261327396) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 103360267518000) (lf 11074117765)) (node (lf 96218878664843) (lf 8264961085922410414108) (lf 96218878664843) (lf 96218878664843)) (node (lf 133604958691475) (lf 122604673957896) (lf 133604958691475) (lf 133604958691475)) (node (lf 13724936101522781798484) (lf 972880882732335112) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1171591) (lf 1116985077504344104) (lf 891820483728162884) (lf 1171591)) (node (lf 12550824083) (lf 9297996775047603634216) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278219) (lf 909832139095752740) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 9002749779680795328532) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 927848738507571264) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 981897980007891022) (lf 35738222026781) (lf 35738222026781)) (node (lf 1597603) (lf 882810542271004722) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 747687701318516772) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 119858310889496) (lf 12953329821) (lf 12953329821)) (node (lf 1035945575865442498) (lf 9298086860234290741312) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104127639725) (lf 115461539463250) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 1098969576328527910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 123158389325859) (lf 118760812396592) (lf 11208417415)) (node (lf 103915460059277) (lf 8855364982673246896156) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 891817738975625228) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 1098953083654373384) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1204243) (lf 119859855065178) (lf 108857825820742) (lf 1204243)) (node (lf 1548437) (lf 9298113868637915480104) (lf 1548437) (lf 1548437)) (node (lf 68725718605853) (lf 860290894061338662) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609204256956) (lf 801722100888240148) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 51131384569883) (lf 981901277938794580) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 1080983768879988826) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443547845) (lf 122610043551804) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 909817289648767012) (lf 3277083) (lf 3277083))) (node (node (lf 1315106069458231330) (lf 927847081589604376) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 6936606350433440595976) (lf 7449731119) (lf 7449731119)) (node (lf 3490127) (lf 118758396526630) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 9002857878166480322602) (lf 1204357)) (node (lf 127005875364007) (lf 7084306414808068325404) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 8855446081551400173658) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175186156) (lf 747672308155727880) (lf 16175186156) (lf 16175186156))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 9002920932959310135346) (lf 11476885643)) (node (lf 91277957943850287122169870) (lf 864785697729937448) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 846753699786522636) (lf 17249018101) (lf 17249018101))) (node (node (lf 10182981044251920580612) (lf 963865988708352046) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581239) (lf 1116988376643207214) (lf 1581239) (lf 1581239)) (node (lf 12987084341976450596896) (lf 891817740988891178) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9445859000902036996286) (lf 846758099175309332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 1117024662070427760) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 8855446057362144362542) (lf 1564847) (lf 1564847)) (node (lf 991345) (lf 909835989198389318) (lf 991345) (lf 991345)) (node (lf 3244331) (lf 7748515306650433257508) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 97861903990832) (lf 4630585349)) (node (lf 3288670217) (lf 1008900885000749084) (lf 3288670217) (lf 3288670217)) (node (lf 1513271053890756686) (lf 1004384089891045384) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577880275) (lf 7231925392399170682888) (lf 16577880275) (lf 16577880275))) (node (node (lf 11610988677) (lf 1116999920441557020) (lf 909830484996472892) (lf 11610988677)) (node (lf 1369155862660497448) (lf 7084369471799921393704) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 9076798001593970114710) (lf 860278799299035172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 945832893065330700) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1116994973712973882) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 12818448432) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 9002920916466635718676) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826967) (lf 927833887449874456) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 8265006138411358617658) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 115461539381328) (lf 16846250187) (lf 16846250187)) (node (lf 3506487) (lf 1062939679261425700) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 107757508788272) (lf 13221798021)) (node (lf 129204227498123) (lf 8264979100320919928860) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929206034056162730178) (lf 122604674056200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 7305793433487435923464) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892706443) (lf 107214062059566) (lf 9002920942854914785348) (lf 13892706443)) (node (lf 133603213598867) (lf 8265006128515753967656) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003407855819) (lf 1004418176631062564) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852565098911132447113276) (lf 7231871355800711905300) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10537361555) (lf 1008911880586788928) (lf 10537361555) (lf 10537361555)) (node (lf 1423172670715281436) (lf 1135020367338766414) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 958565) (lf 1004413779524010034) (lf 958565) (lf 958565)) (node (lf 3260685) (lf 972868789983297572) (lf 3260685) (lf 3260685))) (node (node (lf 15101075617) (lf 138550008840216) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 9150539929242110165056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 14497079388) (lf 16980517101) (lf 16980517101)) (node (lf 3293509) (lf 7231970444888118886438) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1122313) (lf 95668450738200) (lf 6174670896) (lf 1122313)) (node (lf 130304812884133) (lf 8855392004271011168284) (lf 130304812884133) (lf 130304812884133)) (node (lf 12544308438262509764628) (lf 118760074739724) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986798647) (lf 9003074032256896827400) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570453523) (lf 123158389948512) (lf 111056849076298) (lf 5570453523)) (node (lf 2007189) (lf 8855419032465845207080) (lf 2007189) (lf 2007189)) (node (lf 68725718556701) (lf 1004411579695415334) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 81369229557780) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 1117010368419266646) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557073053) (lf 1135030262943416416) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 1099000917242314812) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 90166127886372) (lf 3522845) (lf 3522845))) (node (node (lf 11342749829) (lf 1116998268757737496) (lf 11342749829) (lf 11342749829)) (node (lf 15772278987) (lf 9150593980134220103758) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 666607514862911496) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 9002956955159259398182) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 909820588586516522) (lf 1204359)) (node (lf 8486322021408760414342) (lf 8264898035527627112476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 9298276025712291807322) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 765686708812726280) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 878304192388087836) (lf 1062947375842721842) (lf 1155085)) (node (lf 131403384971407) (lf 981879288041783336) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 1004413777510744084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 118756651433996) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 1080959579020197934) (lf 14295408787) (lf 14295408787)) (node (lf 16711688375) (lf 927841590339813430) (lf 16711688375) (lf 16711688375)) (node (lf 1153045214564909216) (lf 118760074985514) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 8707709960891962720276) (lf 8658067553) (lf 8658067553))) (node (node (lf 188431) (lf 1135043458626453624) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 7896071254737473241142) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605658701864) (lf 1004418178912763974) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3359023) (lf 9002893903664964468772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 1062947375842476080) (lf 2483200005)) (node (lf 11342749833) (lf 6862972507520915324956) (lf 11342749833) (lf 11342749833)) (node (lf 102158438002440724053245970) (lf 1004393985495842824) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 801715506637062152) (lf 16309182643) (lf 16309182643))) (node (node (lf 1417357) (lf 107213927809064) (lf 1062952873400860732) (lf 1417357)) (node (lf 63225878470707) (lf 9297978760649094119464) (lf 63225878470707) (lf 63225878470707)) (node (lf 136904298930389) (lf 122606552743972) (lf 136904298930389) (lf 136904298930389)) (node (lf 2072701) (lf 1098955282677628940) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 963875884916981824) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 14497079344) (lf 1990887) (lf 1990887)) (node (lf 17248821441) (lf 1098959680724140052) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 1134999473395925016) (lf 1318945) (lf 1318945)) (node (lf 11953940565910645915652) (lf 8855392020763685584954) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 12818546768) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 6936741474914936373286) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 1098986069003108400) (lf 2617434119)) (node (lf 6862972516324592599178) (lf 7822284264148849655836) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 1004392886252634124) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 8707745983091911983112) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9597722761) (lf 107214867365946) (lf 1062957271447371844) (lf 9597722761)) (node (lf 1466517) (lf 7896134297435675148328) (lf 1466517) (lf 1466517)) (node (lf 1126021967331868826) (lf 122606553104420) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 9002758786880050085908) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12550627475) (lf 1116998271643877440) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 1080980470345105492) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 105015306584114) (lf 7315693637) (lf 7315693637)) (node (lf 3227925) (lf 6936741473815424745508) (lf 3227925) (lf 3227925))) (node (node (lf 352291) (lf 1116988373152940056) (lf 352291) (lf 352291)) (node (lf 663623) (lf 9150593972437638709312) (lf 663623) (lf 663623)) (node (lf 139104127590573) (lf 134154915668084) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162443) (lf 846767995585265702) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92368171745412) (lf 116559171977240) (lf 1098993765584617520) (lf 92368171745412)) (node (lf 1062952877763674276) (lf 8855419025868775440412) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 134704470319301) (lf 1099000914021089292) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 7231790286609372577804) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 136352529481848) (lf 1062964968028782672) (lf 14161191059)) (node (lf 16443023509) (lf 9298167911833444024360) (lf 16443023509) (lf 16443023509)) (node (lf 778331) (lf 945860936248999974) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1062930883168043028) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1008926176385433690) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 7822239238048180518958) (lf 16980091053) (lf 16980091053)) (node (lf 843815) (lf 1004413780731969604) (lf 843815) (lf 843815)) (node (lf 3522847) (lf 801730898994544676) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 1080980466318344216) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298276019115222040654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 666607517010395144) (lf 16040911023) (lf 16040911023)) (node (lf 3359063) (lf 882798990016774186) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p32312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487627e85128a1f13f4287451189fa14427f3c1cb1fcd47ce1c991f287870ecc1e1461d8a0e18728e9c1e523a5478e0f391e2a39b0e4c8e651c5817a47128ecc3b923b1464e2c59192a2ef1cb48bb51b18b5246c290dc1d3234d465631f9194a29f0eac8a752198ac2457290bc1d10b9145fe283917ea26f0e4c89b42a5872e0a92216c50b0859097e0f3825e84c7079c131426183ce098226dc50709b50ffe1db83fe884f142c21344258a161092215c50b08550c561ca831488af0ee422b434b87260d2a1a2c39306890d0e1c98342843f079410f421b83ca086a110c1e5044109960f3826488bf0ee422f44598772116210cc1e504310f561da83d4896f142425b44b58a1212d2259c50909650d861c9836085b307a416c426783ce099a1e9c3b507a50f3e1da83ce87a30ed41e8445d87721172257c509095d12c628484b0a3bf17d488f44e38a0e138a26fc50709bd137628384dc89c3141c270451b8a0a146a28cc5050a311476282851c87af0ed41eb51dd8ada477a8e8c3b923a146fe0f391be8a9f153c8ee51a5839e46928a4c509229148562fb861aa42703ac035821ca423050c907c81b0ed3214c3b442a78432087c2c282a6a41b0344151520b8f6e201641088048f6b214c3da520980d606f27fbc15b03153b5e76b8ff6a40f073c1d352058ec6212a901c717054206f21ebc0730b160f5a355c1e90d621aac16c520181b2035401651ff803614e40fe51f98a82008c10e4fe789fa1cb42894f419dfa413c0b98ea09e4f1cb427981131be2461c8fc4edb9db611b42348f269db73d0423a90e288b70ee422d4ed79dae3b6c23a8fe69daf11b42348ed6a3fb13cc8f2513b872e034489d51fb8a6607f28fcc1c3069e053c0bf51f782ca47d606681bc8eef1f3c3bb51e5839647928f9c6b1068947c612d83448a2f13f428b43c380960f0a8f7c5f30be215428f6c81b10a3214c4284df189fa071427985129bdf37bc6f6cdf102ee05e46f64df19c0205cc6f84def9bf637bc0ba8e50a35b15cc8d651eb8dfa1c14372445b8c7e116a4b0c961116d47868f08a3a81630564058818aa3d31cc42ec86e69fef3b7c7fb846b1fd5479e82f8f0108d641fa22dc10908b5479627e872d0a2645ec1d0496192c20d3c4a451e3876e16ec2a851e1968e0d3c59b51df809e09e40fe51dd8a82008c10f434787260d1a8edc5a5010614c4124882d0f3b1f043ce51d981fe11728ebd1cf23a5475628485050989474e033821ea3a3141c2848456a39f16242c28716858b078416251cd8d620d1a8e5c3b908b54726023807ea38f41ac838841720f547160e6836f23810d261c98348a3870e4c3588348a383056c0c851bf8b76026c13251bd839a02ec07442a9872e0aa28ddc2a5237317fc2fd8550a36f077c041824aa36b0fa41f190d0a2570ebc2d4912b236146ce01e91aea363077c045824aa35f157c1df47d7902a1f5a3b1c8150ec51d963e08764a35b015c0fe51ab8a7a14fc35e51218b164482214c50501a610a239fc73f0a3946a639f81d7074d469e06880e8a34b0dec8d1c735074d4686390839ea33f074c1d3482f8aba20ba8cec5610b4a077c041915d0492466e89887808d5b1ab43978716a3330ed4285850907ad460e0ea91828a3f1cfc28f47a781160922076c8590f4d039e07681a701cd147e28281d70a3d465e06980e4a32b042422f430b871a0c2a8bbc38922ed464e1879120a32309ac8c7c04f03f94636284813b005a055c0de479f90ca1e7a8c5c1a9037203928c4c4fd0a2a05f48c3c8190ee7217c3b946ad8d5a1aac2a8518583a6460e06880ea83fb078c0fe421d83ca0872890c1e5224146060a884d4a25b142c06e912ca2ff1acc22584dea2fb0344073517b8f96207e410881ea2f30e348bbc1cb0745197e32f86e8a2eb03440cac1d301c5064e0c981a30329458e29891630b8d45ce23a80f1023145c62fb8618a2df20cc3c2516d8ffe21943b3516b846a07c28b4c6c90b8d459e11981f0a2cb14c48b1c83110b220928b0c6090b85457e36484730c9d45760ed803b03e5456e30391598b46170a8abc1db03e5455636585c4a2a71f4c419c84d10654546365864e8e971d2c424864e8fbf1f7c42c87d0a29f158c0208475077d453623680f30231452e2b281f2a2931a2409f84b2a28f07140d085130ef2219440b51458232450e3c3876190761d828a0c175015144fe3b5882110a944f62fa8618a27717dc154461d8d5e137a2e4c5050a3d17162e485230b89185e30b86ff0c3944e62d185c6a26f1ae41a240f981f603e40de51358f4e2164422512d8c0210a2377c397054d1bb637686fb0ddd1f9628584288f271f943c947db90b21f7a3a2c7450fb500160028003225944ce2038faea26321643c9512f800a00042d28248905f1b2c2e347f78e961fda3a3c747105d44b61968625058d1eb63a587ac90b71f8442687f48f1f1e3c42d87a8a2570fc43a7879aa253171c3ef87e590b220c2151c39705451d3e3a787e48f2b1e3c42d8794a24f121c892478d90b21e32892c3b30785448e3d58797909a1e5a09dc139027a00b209bc13b026e00b21d3c391074d4486039821ea23f141c1fa842886c30d840e783a687430e241d0511d80f601f4016511b87b60fa473241f183b607c288cc6070c1e414288bc06b00de06f288ac1cb073d) (ReplayFast.packedGroup 6 0x2dc42748a3ca63b139c27a8a34a63704fc25b49af89ce26ba98cc6a523e14c5e0e48146a62b19cc3485313826204cc591530d82624c32081c107020606f2988c04b00fd4c3e00a801d00fd4c36392928583924a12985c6ef054617fc191831723a54c261ba91a2a60f474c8c2530582b60d22981c6fb0c35048e091811d00594b2613185f925912fde2188bf6a60302f40734bfb885e2fea97fc60101ba10aa971c13525c54bf604892dd8b62098a959c36f256548ce0e59232a4d34b740b3926906914bee22284b2a5cb180497252f98b72099297bc6a50da920763f6881c823b055c08e818ca5eb13c40e492f0a5e704fc25a52f1a43a476c36952ef8f721be2976c45f09254bae1089280a3e31c7c8f852e9a4020aa2973c3b9076e1372972c0dd05514b8e33c830aa5c344b48df9202a5bb0ff40b284e0a50f0fd496e47eba50e1faa96fc16103794b7637d86ff09c206bc3f252dba4ca0602933c14f0d4e499c0c052d9835e138296bc44522914b562c5807307a9480e06e9202a5a71d6c3ec5197817a465a954c39325514b4602391bb00594b3e8ed921ca59b06bc07552cb8ed21f1c1d152c98b761f92925c6af24954b1e2ec8618a41f0714089920f1be14b162459124a58705740c8522d839648b2934c26304be16ec93452c19016206295fc3a103024af63ba87caa5771ccc92c42d58ffe205c28b4215842a0b5401652b98e7a467a8c6c15702b24472097c0b5231904b6097812d058a1eb43a4529b829e4a6a95bc15702b200b294dc35325354ad60988146a347074c8d152b382b6470a958c517241f483c0a452af8eb620e2956c6810e2d4aae2f7841ea5531ad41a386398c721c5a953c1cf0e7a0e9a14bc5ef052d4a963e592a3903e145a950c14f069e060294fc3550e420e8294ec4f50e3e145294dc6a7066d4a662d88260a52f15bc89252958e764962949c721251d4a4639e861aa51f0e84946c6d5251720ec3e247dd8fba2072944c829250f2004250484190821842942c517241e051a091c0c10246063291dc72b24754a0e3999224a5030a8c15485fb04c902de03e80b701cd49fe1cf9223028d49f6065842089c71aec271527b8226050a93cc0b7015a00b293bc3c724eb19e4939c135094149c62ed86168bd303b43bf82c50cee17a4413526f8bda0abc91d526d81a20934377523ba476210c308526b8ed2050a934c16709c1499e36a92658eee2182931c1d524c3034c075525f84ce0a0292ec067043944f62fa80d3227a03a420287e4a3e347c428a525b8266051a92cc1d10a39495e0ae84e0a4ab17ac20f5253835e0392928c15109de493e35284d4a49b026c205524b87ea1382924d21922de171a923c0bd039a48da922c0d3248702f4074524182ce1aec270523f817e03a291ec1c50a2948ee0e192398e560e8291bc0d301d148d606886eea4671cb41d05231a30e0602917c1510301487e068921ea45b1cb41d0917b0a2948ae06991de8f9f1cb43e75229817e104a913c5eb078e1082421c7cd108548960ea851c9083210428b52238ed61f2a420c81f10814886068824d243f17dc37752038c021bba14cc5ef053147de35284d2a3e31b548edc83b1031475e05e818ca377018c03281bca35f068441551a18bea10aa8c4c6a5109946067b585631ef545e638f917389ea48728b4c4691de51ef63de8822a2cf1b4c2ae86d4a2bf0e5c901514b83be476a8a3c4fd228d0a9e0f282a6a2830e5c8dd512b83ca475a88ac1c52311144e392851290d700e48a048698aba457a433c56522a121962ae916890c7141c8fb485f872e47c242ec08b22551cfe282873e90b30e248d04853875646ba3d3c5a90f4d213627f9180909300fc8a5483f8aca455a410c72d22f1205602091728cbf1cbc32f480f8ab6459a160c1e1058107b60ed81ec87470e241d14297871e0a5a123c1df048d092e0ef824a8493077c124451589fa1452186c38d0619082e0ee820a841b07741064299871e0a621f8c3af07e10c261c6830883df076c0f7424583be0912163c1e1058d0b0e0f082c28f9f0e2488a439f87120e7a1cec38907390e6e1c4839a877f0eac1df443f876210fa1e5c3ad0795110e1d8844289ab13fc26a441f8a06107a3bcc7cf0ef11f363e787cc8f7b1f3c3de47b98f9e1ee23b6c7cf0ed9068641081a08eeb20843ba47ef90421fba3e0c821101d1dae410876a80231f04008478b8f821e2a3adc7c10eb51ec63e087b08e9b20543a647f1902a1fc23acc8150eb11fe640a87f8907b20fc41e47ed907e1fb23eec83f0fb9200642988009077217c42e480b90be202a3fec85f0ff9209e43288268ea321943a8480990ca20223ffc8650ffd1fa643287e88f7721943dd47b390ca1eca0aac83b02a920b641d8848902720ec40947bf90761efa3f0c84d0fc11e9642687a48eab21343aa477f90b21dfa3a1c8590e851fce42c87f28df321ac37c482b90d21be2414c8670df1209e43186f88a6320a42984825904e14c23bfc8250a611df641685308ef720ac29841a18efa06823bcc77f03411dbe3bd81a08ea31de40d041558ede0552008c75100211d363a680108e931d2400847438e8600420f9c1db0aba07ca19ac38b06690cde1c5833689a713fc269449f8a02127a24ec5010939128628084a08843140c21043f3875e0fca220c3b10881)) (q (ReplayFast.packedGroup 6 0x8c46308395072e019c110853f1ba2168c6cb83df1b594dd61188c611b4e37a61ef8dc29ba31e144198781046231cc01a9375007e001c2ad81db0efe18943169161195e37a46e8848323b14ee69bd81f098cb4de42d285a318c947ee1f183df189931ce8fd93bb27713196632914318e54ef6304859ea77708e411853b98462318466583df19a547ee1188c6126b247ec66583e3187147ee8fd823126b2462a9dbc2ed050547ee11880bf23f54ed631991caa7371b3c9cd53b387260e5c9d543dd846231841ee83e71b3518d60798393072a4e1c16c86351ba54ec607880f319824e1c66a53af810602149d6cd15228635f29d5c28704fa16c413351fb872a0e5c10c801323f54ea61968b2ca3f70e541cb91fb043521961c98395072e0984432825ea74f09b49be53a58f6a1dba9d1c393072a03f416c53a1a27e050a9cfc7d50c4a20b4326539d847a4d629c0c09104cd4dfe04180a2a6eb31841ca83970aee15f411080671891450e1c98397225316ec04d8266900b20144154c85990a10fa685c03503d9341e2d483f099ff20142504cf99b7e05d46504cf3844214fc16c4cef81e6188c21f4ce98a06032c0d04cb781e2450a642c7f90f1131861ca8397187b162c039822090cb14f400e822084634dfc6798ce9196e219401d8c61080e342c2b0937519de44a49bf8cf319d232dc432803b18c2101c685937503621c2c20184e119f200d461e80011a0e08c464283f3099e33fc24091d90a6e0f0a432d37f19e6219468584070802318467c808526f608c49c08c8490cb4dfc6798ce9196e2194630840319f233bc9cdc56122ae45bc89c4cef9a0e08c464286c919dd21969ba8ce9196e15846838231190a48643c288330b8e2194677c6cf19dd4dfe6838231190a4e6c237937ea73733a465b938980864e0e2b38d0d877e1f643c5915699df33bc17e8d0c99cf181c2e14231a70608c468684731a0d08c69c18461271233a465b803f0e161c0c0d481b119ce341c2388cf30ade0f0c11887890ec604540ba84f309da318420184e10a3a28129cbc4a3271f01a41ea4d03811616a41f94ce799ce340a675c085014d339e1788cef05c233ac9c1811308c233a465b870b0e060e541c886990652088c9a687870f7e341c238846719e633fc2b786330cde1afc375835b065a339c2f1937ca7074e0c683538b8c3e0b1a9c1cce9196e076c9c58d0d10924e2c686938319d232dc2b29389007e1e243c38763105a0464434864f271e342a9c5d38919d232dc01f939704621e243b1938b023108c661e8ce9196e08c49a6539799d232dc01f939719e6159c9cd878922ad4e6e6748cb70ace00fc9ccc7d7077d4e5e2b783c3090a340a9c5c17727154e3e35f938ea72b05ac35f8384a7271edc3b58142a7231e243ac80a6a71f05ac1c9839102ea05dc6308cef04f60e129c6c6330cdd4e2e1788ceea70718949c18ceaa71303cc0788cff19d64e1e1c98395270b042431f82d8a7070e4c1ca861f0c460b640848cfea6eb16949ba8ce6a70333a465b91570aca4dfe17b8d0ca6f71d54051537187260e5c9b8519180ae15cc8924ce9a32206e40d482ed05ea0b741798cef1a1a33ac6428ce918c24dec67991ad047e038a9bdc1730c4a03c41d58475102a1d743b080ed0faa0b1c8d9832d1a164df46734ce999d206e40d4937b047e03aa9bec393072e4a629bdc2f51a1a0bb467791910e161c5438191dd0c2a342c37386090d962dea8c8c70b07261c0c1cb839103ea07ec9bd919123ba09d46748ce71a1633bc17a82dd1a1a1b9c67586cb065a2b3c5c282ab17794dee67482f3190a31840fa870b072606a40d8839707220bb417a82dd19de062c6868ceb02e64df450b8a5514820cb41568ce714ca09b48f4937b1a154df667781f507260e5c9be826d19ce0cb450a82ab147d4df66868cef0e161c0c1cb8d0b0dce1b2c52482ab14494dee3658a68a6f315548b053778106029a9bac393072e16842d18267013633e29b9c32d236f16948db47558eaa1e12962c05525894d9e9b381f0a417482c99a53718122097a9b7c7830e8e1e14419855b0c124dba8a1c117228607b29b7c5c30a52167a9b6c62d01ee10fa9b5c56f090a0f0a962c56f25894da68ab93678c9a4d964168786a6c7015489253618ade0f0a9afc6250c9908c61188ce8a6bb482c250535b8c6647629acc395072e4d5e0338218a6ab0e2c3538826a6a71ecc3e153518a7e0f4c22a463d83ce0794152445588aa12da31cc63d0c714d3e35386d4a69b00fc0f6534b8e7648929a4c1d5268f1cec2e452ab81964aaa9a2c0bd268707340c8534182ce1aec26f52f18e3e4bc299fc0cd019e00b290bc739242d4cf6399851ca677053c35383348e7f075c39f53398d0e0c5299bc377074d4cd633c813506194c2e1a98b34a60f0344983930b23094cce27a8180a66304cc339849ea65f1e2c3be532d8576190c180526789ea0d4c933532b8a2e4c943dcc7b910454c1e18b8323243602440f380d103a64c1c1d386fb0dfe0aa42a79185008a019c8e9802d0a7a4cac132815f059e0d1a995c0bf24354ca623d84b6a60f0c8c90d809101a20d741b8928104ca14f4983532789de13b46054bfb886a2fea537c435085e29ba918c1c502a213a4918921ca64b04c433a830ca647165c5b9532182ee05e4742531fa63a) (ReplayFast.packedGroup 6 0x1694123824b058e0d641ad82c10b820a4c14880890c4e18ac3958171060a46ba0aac30102aa323c3ce89e908e2357a4f4cc8f046206a40d883971abe063c0bb8a430516349a3cec0430ace455c3c487d719760efa0aac0430ace455c3c288330f0203b489893890f3a05546438c4918de32bc2d09161191505561968155048e09142968357801a0b1a0aacc81046103d619687bf06ae071c39083a30f961f0c0d0882701ea022435281548f3b010c2b391570f0a20cc3c387bf0f121d8c3c080ed226208c41c980f108e232ec19682c1058e0c14296861f048e092c1458291011227ac3ce8c330d8e04540898357038e0e8c3e3876907d2051a08ac393072204541aa89e898670d6c08989ec93d730cc4f586991a7d27ae4f5866e986715a46f149eb8d7e0d6c0898171186627aa65dc0430ace455c3c28833197631bc2d085350a8a330462483e51b8533062e386bf0cde1a648b08d3e997711c46904c818516322a62ec0431a192f062d285c694bb1c9c34883a3010f1f3442b405d90b6331c62e805d010d0f665e08bc309d22972043ccc519820f6464082f719c6158c3128d97010e32ec6248c6f19c216846c04c29905a20d2043c2f719c6365c3128563198a30a400180870d9a3372614c32d0c4a0b1c3d580ed0f2e211432786cb19c246c42028cce87b333040d481b1021a0c040c783d88efb0b1c3d8877c87b330a4230846b19aa336434c84c709460f646694da784620e1c146828f235d27ae1188393070e0e4418281a10f9627a44f58cf38e4e0e8a621c355167130a60788cc504620e4c1cb8c2919760cb465e828b188628fa614cc4919c2157c679405d90b6331c02e8cc08f3b1afc2e3405d9b4e0e4c1c882ef05e2320467180f10082189402e879d10961d8c08c816b1bd20e123cec56300820e4c1c8864f0d7e0e140b581190ec21f541df405d8c4a158c020834d07563174614823104f609bc6708cbb197a1694145805d10d21e743ec83be8f3b03c411883870eca1e743d880110232045c12382c5029e0704098915080bb010402e51518ea21dc40c04de999c618942b180410d7e021e327805da732212a008c1dd010e01740084da785de0bc4640847519c5366e07f81289b2f11bc66e4d798a8a19ba6acc5a10b8d332e267844087b30f646654d53841614ac1624867a7321eba42dc86705ba216c1708ce299e701041df87d90eca0464621c17719b9216e4338c4305ba31749c38cd5198e33cc9d18c8110b632ec9b8826f189233146ac8ce090b7219c16e8cc71886317467993a319020e4c1ca82d901de4e1c66a84690c46354c42d8ce118e635e2679d38719aa11a4311854518de32ec6798ce11b2e216e2028cdd199e022c2d484cf0882216c1f94d97a7620b7c6404cf38a8a31bc65d85a5270e3354234862319e632041718cc51b031b2c3278847106620ba679d38719aa11a43118cf31096193c3658d7985b633126accc731aa733cc4254d3784d64dc268ec78d0419345e32692050231310e4338c430ac60b746634c4390ce0b8416e8ce290cf219c2b38565188531960218c6499f30efc8a985c28c6b03bc31a4cf38fae453a63ec2251a5931d63068d8098e711b4311915098df0e4c1cb938098cb31940f8486785be219c63783e5194131be4338043046208a40f6938718de0f946db4c6f8f121f5c23583be98cb4e643c44867846208a40f78c6b0f0e1e1441687a518ca219c6c74c65989234546328d2d046208a414582b698cb34b43078d8098c33454626c28b1a5931261c983970b624e02433c86718870b846c94867a70e361431182db05be358c64c846d10cd0f7604284cf07e508c69ba8d3718ca31cc2ad823118c20e541cb8c4307ba366c6e18d5903de1e243ac8c7d1892313403382210a7e4e8c63783db1b0131be2038c7519f24dda624ccf307bb34dc62183df18e6156c1188c611b4e07bc3c4875918fa0f749ce8c4887bb08c463083dd1af2101c9bf8c6e9887310c1f58cf3846231841f18d9a988731941188393072a0e5c6218d1707be35646268cf31a39345e6218c65046231841c98395072e354c6248cf31a2d310e632823107260e541cb853d0a8a088400f806705b2310a679c26700ce00946794d37846231849ba8d97228634dc6f485a507be345a6f4c60718e636b62ad8de89a6f4dd46cb91431a3a169469b4d9798e6156c1188c611b5a366c6cb86070b4637a60f78dd1a2de170a6d6c3df1b5a168c69bcc730ab607bc3c2883322c234da632cc730ab6076c6328dd123f6014420193ad075a15f49ba81f10f021e144198de907be36b46df85a322721dfc364862d1b8e36dc2b7847f224937a69d68dd123f6101c6f453ad9ba247ec201840718ca31cc2ad823118c2369c6cd8d970c0e168c2e188390f1607c4111823526b231229bacc730462088c119823526e947ee0dc81a901d137461188c6123f637429bad359188147ee1188c6107ca0f6c6cd4c6598ca31f61188c730086318463e8dd19af20f7c6c04c7d846231cc01d8c61080e31bc1ef8c7498cb08c4639855b18c231f49ac822303de3194698cd3107be34da63ecc73006a08c463091fa98cb31cc01d80430f0a20cc9ba8dd118ca31f29bacc730ab6363c8b085a50b464eb26e8cc73046200d4630870b0362100c2708dd123f747ec6244dd1a6ea))) (q (q (ReplayFast.packedGroup 6 0x142c68283d71b4136ae0238d97847a32ea6c0c46f1bc1343e284850b1a1e0f5c6d54cb38a12141c6594c9f9b02365c64f4dd980d247226d3c5050a1213226cbc4871bb1315e62b8ce11b49330e2b5912499071424285857f0afa34241eb8da48fcf330c3f38c83193d36060648dd89ae7118c0648d8899bf16c42f24c9f813e102a641c56f26c51f9e657809f035606cc6568c9f031a329426785050a0e1f9c5ad8a3509e62db23f3c4cf0fce32c42aa85a307ba1f6c4188cde8fcf35cc0bc8c9704ee1f9c6414d738a0a141c5398a7d09e2178c5414cc3998632b46b98c9e8fcf00ec13887e7191135ce04284611ae61fcc17a8c830ab600ec6b887890eb21f5c05383bf02f2326c64b847f05ca329407a8c909ae71e046b882f5190535c62ad915c81eb133c07a4cdfa2c2323266bc6cf2271330e241848b08c235c417f8cc919be335c6688559007a0efc26787d10fe603d41758cc29ae3118424584891b1200ec9c14d698c46281c8a647498fee1d226afc47d19553566312864e9aa704cc0e4871f24224872694c7d5105a349e28285091a43193434684c89a27168c3fa87f70fc21f541f9800110a53436034919899f311648e88ce7802e14dc8924ce38d324752670c5090a1632523a5c74b0fa933762408caa99ab11e41e14bd98a0a141c53d8c0509d2302a5cacbd9181e0abc5ca449b8a0e142c24cc09b0b760ffa20dc49b0932107420d91ae8193141428484c2818f031c064874298e314242838c7094171424283850b079e0f4429e801d07fd281e902864e940b1bac17886e4935326a45058a0509ea281a505c4e909de282a609c3810dd10a5e065829697d72fac2188c1297db10bc5f64ccf8e261c0430d4cc5a5161b4a660cc5507d636f265dc06700fd32ce07f845e995714242838caa995f18cc8e84cab81fe1162638c3b92329318e63883d718c5325603483d0986b142428583db18e20fa41e880691869323e38f86d8991719cc099872707461f1c3b48801028e321e1f184a0990329ec63ec4e714e531ee35d8167069131ce39086a5251d31be2d1855f19f131a627e84f10c8e144c8f68690935f0da48e649a9935226bc4d54c6788fe0f0a630c10308f6472a62cc1a324a5313639c922498930cac1324c338a5a1102314c6290c5a0cd2616d2190ec302149bd475782321d843ab47f98e0e136a3d7c7f90f5d2e068b28ce68fcf16a404183f30fce1d6c0514b7f8d5e136a4f5c6cd14f527a60b9914522ad2446131853d04391eae11b8f7a8f3b0a04143836504cd1e5e04280a28f23132c3c787370e2d1e3e265867f09851dc62bf805b04190fc604285a307e11b1e639817310961d8c8a646c3861e087a315c43f0c9a125c34684c68c4f19a437345e98132026c1a445c18d124c6a292c0f7058e1b1c8ab42c1807e0cb4078824b0f3244c43d68781058e14948ab42b5841a0adc3d28790848f08940f841558086159c1df4115851634fa044c05d022a0554044420b8e4e0e7c043c0870d2105562309388822b0224230805d10b608c46a78c6b1932082c1828307048e17041608d8f0c4e00fc42d8d4f01e231ac0aa8d1522ae1e243b18119022e07043c287a50f0e20b43c080ed0b4a0d34616823103ba0e1c1cb83910c4a0b1c327886906620ccc3628115030234b46d389110ee208942f482b4858303c4118827b05e2364c3128c7d058117062b28626848f353c1188c99041603c401f8d630b82455c29185250ac2363c6248d15065a4d3416382010f561e5c12345c19ac6353c64c80f1007e1702105c23118fa00fc1058d6303da03c42e0c4610f121d8c08c81771b19082e01f80f104621b0c1054089811217043158c988f07159431281f1058a1b1e076878084171b1c3c081f10a4a1484162878f04151b1e3c680ed1aa518ae02e862b0c4e11cc6c646c382aa3182315cc6b0d86216c6a7823118d618ac0aa8d1501e20d340ee8393072e0e445c08b8905e20afc6c986c704f60df41bf88491b1e290c5ca878103861b2407681148d8f0e5c58746c382aa34546268230858300fc2b282c103e118ae0aa8d1504620e541cb8c4d16fd189e1788d928b83022402e93890b8211c431345c1a7121704655462788de0bc465945c188ea0bc46f2435983864afa160c39307221e243c38763105a04649ca864e82ab09bc9b84115858e0cc40c092bd10b103d607b862d0881022602e80891ac631a4021856701ea1e243eb81551ae6214c08a8c9482e333a441541558086159c07a87811892344c898823103ba34a414587a7080a35a208ac4711ae103d611881f1044a34a2044c05d10b602246358c6718b2010c2b391570f121d8c07880f5023211c463d40f582ee31ea044c05d10b6055464c803f1a9e30b4118830106b217046c7856122ae1e043c487870f0a1e0c89880ed0ec620cc3a380891a2a31bc29a85451a5a19bc112868d0afe4ef2044c7bf01e208c41c3832d0b4a05c416382c1048e092c36386c30c4e0c1414582930522022441581150342070407a45c1989215a468a832d1a5a03c41188393072e0894145934d15561e0419380ed271619ba1accc9904620e4c0d481b1072e1afc1ac8d8f189234546c6818f065a05dc6268a3e86b300fc616856122ae1e043c38785226203b43df883302e234546ac8c6e82e303c41188387065a) (ReplayFast.packedGroup 6 0x12722bdc62d058a10fc99a867926b913ee07980f109f6312c31f8578893714242858cf0814733846ce8ce10936028c17a8ccc814733842bd8d671a661d2429e855b014608cc63181ef19221e146cc883322b636a462a84071af515ee178849a8147338424d87490a7e156c05184fb007e27a42308caf189611ac6948d7a89f7142428380ef01e6117c625449b8e92150468784fb19c2126a27dc5090a0e188c3128c4b232a15e224dcd3d199a076c67b80671a1e155c3a485430a8214fc29e84fb0af6314450587e70b22318c0238cb31922312c6cc83b10efe16a468c8091005a03bc07e849b0af1314669e8ccd1a1e00fc67b85571a6608cc0f88787105a378c2958da71af61a3423a864c8af733dc2ab8781108a15ec01f81f10a5635ec624c4750b3a19323a7c04900fd1d263a48d010af1126e24d8d99075e0aec0f080910e9e09bc615c0ed03c21dfc16385a118911d3e048849b1b320ebc38481b3068e07bc3c0877f0b42168c13282731b511d266868cf71a0a1d2469e8ccc8e9315ec67b823d00ce1424283855b007e34cc11981f10f0203b46a8861f0c5a312c22f801700fd1a3e57d842f15c516461198d328af733dc6d587e68af314242858cec89f715f42bf85771bc616446648d2319ee14ac61f84fb0e921f9a295c04b1b2d13ee2be857f1a82343c6f18591199230ac2bd85790a4214ac28484fb0a0e00cc6418c5122d61e043c487870fe61d8c416868f0e9e312a347c0f308da10fc08b84410c9a193c099868f0d4a4a22641c57d0afe350468785771bc616446648d2319ee355c625846d1905355e11c85050a12141c23c8459003e087c18d84c4990715fc2be85771a4630bc6a08d0f0a42320c6aac1770d9a35a26a0c591199215f42bf8d299bc6338e2428ce28b2315f42bf8d290b22118423a846b1a1e32bc62545918afa15fc6f185911a1e1a646a04d5186060c3c6aa80f1058935062be857f1b4e378a2c8cd29008215f42bf85770a12142c2c88c5107d20f3c61f8d3d99ee08fc0248cba985f0bb46b34c2b8a12142c61783d7185534a62be857f1bc60f643f38c511abe325c0218c4b1a1e11a42c8c5210a56163c2c893669a4b4d940f84d0199c233dc11e80670d8533c66b383d719e133b66aa83d719d9312e284850b1a020f5c6cf4c3f8a12142c62583d7187d348e284850b079d344611a8d0a98c714242858c629a0b08f48e94cfb845208d461f4c518a12142c6284cb183be0a2c3d34cad8122098a64bc6990912475261acc3518d93246283850b01260ffa646c3db1b11316e6f58de70d9e35da1ecc2f3195a0f6465882f5196a1b2438487010dca316c65887130e02323430a860916f5322667d8a8c98b7282c05f8c5a87b3282c1798c5b1a0a0bd416e8cb5191232b438481b319220d2c1ec82ed192d0f6638487010a0a06ac0d98507069a1b34196818f0dd20f62682c2790ada1c240d985b101220994682834705d23442682c5b101220994389870106d23412688c09125ba16c438487010dd248542f24d058c36179267ccc23085e2ff267acc551b05282e04f8777837606ac07446f982f2029a324c7770df110f6364864888770a2c15a40a3887a33d40518cb1141636a41ed8ddd0e923642051c0a30876323266ec30f04312e0666e8a38887733e421e849b19ea028c0f5809f0e261c0430a8281087634f46af8d408877076c2ad843b141634ca21dc5a50afa34e41d885090a0e181c5c08b6908762dba67dcc1d09d2308a67cc43d0936028c6884cf598aa10f420080a31a5d3376282850716e613a45b740a3807610f4283850b101e1e243ac8cdd0b5e0ffc04080a299bb10f424d81eb013e0a0438987010c2a203c3c288330f121d6401d855b19ba4dfc6924cdd8a0a141c30491610b8a2dcc5b785a509ce348a407c03b101d334607b82c6997320c43ed83f0994715fc02d822f0419327e33a8826993b16c41324c5587d20f6c1f28d9d19c2313a628c57f0afa30de65c83d719992fd60e5872d074645ec7f3443d887a1f9e65183df193a33841f58c368ef71424283874f88f233e221ec7e7193e10f43a7877b0e923374380870f0d3a1414283850b1b9a133c60c8bf5085e36f23bdc43d0ef61f8e6608ce11b421f7e1ef8dbc8ef71a342828509090e13023a7cdb30e93121c064443d993e1f9c62a8d5f0e920eac2ac803d087a1d3c6d78db508c6188c1df87d10ef61dfc0ed81e119a20b9c6ab477b8a12142c2bf857d19f60f5c6cc474f8ab21dec1f4874e8ef700f423183dd0fbe0efa3a7cd5f18a233841ed8d9e887b327c3f38c550e9200f42ac8d5f087a375423783bf0faa20b46af8dd50a5a349a21ec7e70ef636d464f8c550e9214b43a743c9887a0f243a1477b993e1f9c62a8749007a156423183bf0fa21fcc07a877b05be35823bdc52d0fce327c62a87490e9f118c01e85591a520efa3a4c7491afd003e26783af07ba1f8c3a787f70ef6003c2204cc98a12142c2bf857d188f33d41eb8d7a8e9336546af8d8708ca02146828d7b07c6311c6d58cf503ba018416f8d510e9200ec1798cc89a0b357c6c380850a12142c1eb83d119ea016403481dd188e00c43a482df1aa11d261d780f501ee1d2262acd890fce327c2ac803d1b020efc3ec878b18aa0bcc66d822903d931566f18d051b560f8c62a4de38a12)) (q (ReplayFast.packedGroup 6 0x13c7f980671bd24974188831705422d144e981c7015e02f40708859005a28e465987cb16de1dd42778c4a8cbb183c76e8f8f0e0e1bfc551822d046e3d648e886c30cba1b9a76ec60f1dba494a7e9d1bf08193b7638386ff0ae21b9c17985731546454c116832b232a3fec7f48edd229e0b743e88fd301da189407882c6a32b14d48ca52538ae60f94856523f8c02343a918c575244f19a4905c7070dfe454c5bd832305c22d141a3835502b628e28d0c6ff22a60b848d052058d922dea8aec5350a6645728f6c5971549475616e83469f030a2410646c38a6a14cc709806724ba1b0c14e91a11f023d941968b350b322cda8e8c5350a661bfc709806724ba1b0c14e91a11f023d948a9919f065a0ac459651b3823200340535197839a038a8cac2dd23413a3e7c78e8f0c122a8c11b8e0b24ba0a2414e8f5f0b4a35843c99378a2d703c46194ff5954e28441aa8a969fe739543648e508bd317a47f986271fea18245bd86cb0d9e3eb42b98571047e456e87083e91cdd454e5bd8b35232e0d449038b449feb3ebc2b9823f21be0fa47364ff39f1215cc11f8d69a14e0fa472545e9a2a6456c38386ff0bd208b47f98f551fb618242b886e71fe917a629a87070dfe2a8c3048faf0ae615c420686e71ad20b742d9c7070bd20d141a3826302ce18042d9515d853a087400e8262a2b714d438386ff232a08dc8b591b323424574373856f0ae210347d78f7f237e18248ad8f62a3671c1c38986ff061e37a416e8e0ca3431c1c1a28347053a466604b8262a32b2a8c3048faf0ae6104a8aec5350dfe45746b4916b233e465414e8260a32b46543048b7b166a0d445a25195a13e40bc1969195166935a65518aa7152a35a43049207217e0d4454b51538c4e4664313915323421c1c37f80bd15462a9c5088609217e3ebc1aa8a9705ba0e9c0d18346a2a7454c8d0c22d1fe63d547ed86090ae23fd65bd86cb1fe9189e38386ff0c4d466629a853323320874301925d00d601cc213840319f9466638387130dfe0a741509199068a0d2418781a31bd203aa8ccd15d0dfe0a748a982370e0e1c4c05e916b232e18248178e6d232a0c5c6f4519794724c2c5bd51958c120ac49d4909ea2d708dc38387130dfe42fc72586091bd2459618d91618b3a2de28aec5370a660c3c361801f05b1456e1968b34a2a702f46b4ca1115462a9c54a860906a642fa630c46d1ad1149631685248b231644630515183924ac28a2c707260508560f48214a257157c66b449d826a1272879c0830df110f62ae843c93d300ec4f44c698e3631a2363c55d0d8d00c601880a89fdb08cc9b74fa189ce4c627c9c1c52665398e38f92f49caf1aec9344deb8e5649ba6f4d3592255339e0e28ce698a313a46284de7807607c26eec03f03e130be2338c2e9bab00f41df4dbd8abe44e26dac55522b533a61c78ce89b6713a49934daf8862489a289c4fd0a2533b63448cec98cf15bc63344558d0211526d4c3532675369e0e1929e9b4b07449614d9f838a4a7242fc6b910bd1e9e1d591b283bf077c3d3484983b621226cec27325f9120e241935a9b33034c8d04d9186460e126c1c1a3035e03a22bec57d0afe3fb26c0c3df07ca3e4a6bfc8e5085e23ca6bdc8e1055622f26b3c15b069531762b3847118b930de2368c369ac3020c2d282489abf4a0412f4d5787f2035c2134d558d124bca0e7c1cf266d0c2e33a830a98f7093463d4d51888a34ca6a0c6171a7b101c0734d3382ba137a694c1d10a35349e03c93169a471c34383864123dd3486359815d08a2137a68cc01f02724d422d9c5b307fd343e2c183d29a1b01b40de4d0b839a033c0de4cfd9a160f8c6858cfd07be3962685cd0b19fa395a685c3e907d6433a684c3db07ca3e82682c3db07ca43ca680c57f041933f61f283db1cc5310616f82db031d089e1188227044a310267bc50b01a606f2678c1c7028533b698d813f08f612d2673c4e924390de61bc91a28bf317e42a84ccd87ea4a1c28e81a3034e138438387e4999702441324cc98dfe1c1c3724cb78e5e1a72659c50725bd32460ea80e89907034c0e9923e990307348cb4c5182a23142631c1c502fd31460e281809897070c9504c478e4a4c5261fc8230f9a45da61bc03f1ad130ce31282c485ab1c940e482d5266105060a087df00ad30be0798cca87af00fc8a281f08283050467183d68e934d8c3f3457b990229d22bcc72524610f762678c3307b913ee02b83df19f9126e11f807e88b3076c424919b0f4d0f5e02b83df1b0505061ed80568147119c6e64057828211640518559188e015c2a991250146155c68785590af2311a051c0a3187e050422c83d900661424285874908c213ec2bd8d0f1bc611e46258c2f07ae34246aa82ed093530be6d28d55185d15ee69484fa8af312146f144fb814630fc1f48c4688b314242858c3682831d2422c8c4b0282343c31180a3187e00d411a855b0a0a14242308de303e21e1c4168d20828305043f38c971bc5050662884fb08b2312c0518c3f006a08d42ad82e10af232dc0f881410f0203b43f9857a88b311646878caf08f6378a22cc5090a0e0ee48ca857918c6320c230847508b247446738c469907028c61f82351a161e1c4168de30c4a156c6934c638fce357c6f14c478a12142c6234c5188c21d260648de28b2311ec657449da416) (q (ReplayFast.packedGroup 6 0x4c6a0cbc1cd017a3e1a027d39d0a760614950807713a60c8c5a28b790e4e071c02781eb27622c9c33a81312462051c1a6876b0c4e21545bd81970d221b0c2ba83c116bd4ec629d831903094bce06992f2a73b14ec0c292a11ebe0c9c9ce53ad886210d45a8539da73a4ea62cb89d4a73b01dc9ce93a38b2e2dd29ced3950262165c9ccc31916514e56394843525094e2e2cb8b46a5e7023c0498cf725e6109a9b7c43326194a8629d8185064e4dbc29d804f03d606142998b791f1e2dcc120938b085e2d4c30092a0a71707fc3928323168a072c28b881b06321ed4593932513a54e0e265844509914e061578b12a6df14ec0c2804f01ce3e3c9b78431086a2d4430080d3162603ac15781d316854dd625b816702be11729b7c5350a664dbc144860303d64c0e120853325434c0c06992a119f94dbe29a85330e0e3e3c9b78603195a2c4c06980eb03460734513937503a62c2a9bac1cb1eb60d341a7834916114dbe0f582410c020844687860921e144fe3928147227e1a42905c3231689347668e8780a1e339b41f190f0832f0d349054185830a4dbc0cb46f38ece1bcc3d9830ca6df074c99b52db83863b561aa8858832f013c11981969017202c3e24197830a4bdc30080d115462a640cb8c9115420d3454b92bd23d9065e0c292f701a22a8c3008a99032e3244550843325b63b5403b8c9115421ca48f69151021a064a96dc18525b64bda0cbcc91154210cc54b80e3039a26c40cb834d2579065e37f8627032d4bde7fd8aa2a5b70344074860115322a5c0ea89b1257a2a828afc43315413b563138ff48e3b00ec38e937e8eab00ec000871d8eaa07c2324c15125b64bda0c2c04f0466027c0c280bd14221bfc0e983a7069a2a8c2f39309064a0c5c1ae8aa7154a2a4c54a871d0cea0e340a786a70c921474550464989fa19247c9418595463fec3008a99152e1cac29986ff1daa0d3417881851422070c1cf87cb103e457c9128aa0a2bf10cc6cf8cc9154d061606881cd015606141b3915f25013b5676a8f5f15414d9e35288289ebf1bfc9124ed58dfe2a8c3138ffb0c022a6421980bd032f284454b8ed51fea3d7c6cf4149a3522dca0a2c149032e05129aec19b02fd481e1b99206a6b7053c35392bea2bf1c1c38986ff0e1a0c448af535387a60364151523fa5ea01cc91f4f878a6a14cc8d38f86a6a3057c88e533b8e4e48c299bc5350a66486c7c3cf8701d14cce19384caa64f0184680531b878215d298cc065096d4c2e2658ced09914c0e039831904414bf60b3834aa5eb01cc10e4e07845a381a8d0cbcd085e2f72188c06f0621035606a91a0a4df1c9c0e3926ea237446c72d52f380e212ac1ea525395f63d6c56c4fa58c12437a054c60f01510e9630491048153182479e40a5839a02f4052404fa4a6013c1d280a906460d345a2832716f201dc4e98727038e0e7c3e38769028e04c418c8b268153013c0549253074a3e947f58b78a5bf4c3c13152c38e364afe33a8131235d3e961928fa49eaf08b47ab4fa595462d141558fa516294af60e3842f1eb53e967d2870d06520bc416d857500964ac603f928980ce019418a4fa5968a274c0e380d100ee0d3438387130dfe0bc418d8575164e37a402581312512051c0ea876916e61f1c3e743a5809e0e947d2529f8e4a072428b43a5874a1e527d2d2530152013c1a68b45253e3e92950c0e70806109a94fc32706322de459389d30e4e071c1cf87c70f6a4c940ff82409f4b494c5a2804f24a62a8c1a6916106362c9c4e98079038e04c40a3822d0ece1da43d987c7061a1bcc1cf4cb399663e9294ec9c1055a26c2947ca9315423f6609892848f2b14d42998fd8841b1e54106528980fe1c54389801d23760cee19d920c86230c4410f433b86764a02943c9c7055e270293fd269168d49be9929353073d49a61578b168fbb1f7428b525381523a3a7c7c1d50a6a14cc8c18f8ea463071c93f4e8f8c123a3a913c1c71eb547b64d882b1138d474658e82b11525468604882a2a32b484428b515d878e12827fdcffb055e0ac45484ffb952e0ab45854ff383963d6a7f5c59d154502960528fe9836a038a7ecd1851f1f03ac7c3c0d30c053e167f38f5fa2f61f3a7adc72d254a1f3a7a9cb4705622a92054c2ed009d029629a85330e2a31640718cf701a2180a000c0a90002029276ec2df03153b5655382b1233e2d22747c60f1f5d32ce1ed8f9c98df47b455145e9952e2a9c1a88a948b6703442b8c1cd01d507e60e6818a809f17a402781f90b66183c38386ff0ae215bc1e086e716be2dec3618f910d9e3ee22b8c60f0aea489c2b84c4b80d20f4a2d9c60f03f21c1c37f85b30ade0f043738fbb16be2dec361c6470cbb0c9c5bc45b38c1e07e49188f8e809f17a430787070dfe197402785b3154608b411b86c30ade1b9c5bd86cb1c2a14ac7ad46c38c1e14d42ba866923420f947a945b38c1e14cc551822d046e3d447058e8f22ba49747af82890b4a4de4418913103be3e1c201857187ca3e12027c60f0e0e1bfc2b985710dce013c551915316f608b48ca86cb07ca3faa150c6a725dd013e17985710ae6183c29a8aa3045a08dc0278ed51fae3f840208475229e31bc3e98fd910660b749bc85b30b4a46fc7df404f8e0e1bfc2b886e716f615cc2099195166a15c429c85330e2a1c1c38986ff013e) (ReplayFast.packedGroup 6 0xc242f3872326120c8c1ae93a92856507427e81c909ea487440d88172886461c33a9445a6aa2a52a21cb07055a2a4aa20c5ab0bc950fe1578b0ca87b056c1b3943b85920d1aa1cc66b199150de2da8caca86b1c1c37f86e8a867070490e881b10321da43b9935da6ba050aa15ca11055a289aa0ecaa7055a2c629dec3191ff54ea655082ad16254e661578a26a2cb0c2418c9164a6572c3c1578b3ca2cb181418b8ffa99472c5c1568aa48bf317f42fc480389964522184c28922ca088c18482b70f461e3419385f70dfe200c2fb89d3039217dc5bc87250c022d4c1448319085e2c9c9958ca326194c8e1688346a62b28e41aa8b7aa2bb1c6c323869086133d7c1844135826a45728d2c4b90a3d0d8637f85e706c246944e2935513ad49de428849f0c864c52184d16506120c9c5ba85f726451dc638386ff069a0d5437389d6827b12ec09e430986120c9c8b24309a7520a24a0e93990ee2072c9de881b0f6a200406887290bf617fc300804f286650dca1a8ff302624a1403b859716aa0c242b8927714762daca0f8b6126071c1c38684470cb61902184c0d105760b441849303285550de18c9164a86b165c59454338b2e47b2a18c3b9076a23ac2e088da8ee350744e3941d168e1804144916504460c643b851d585da4752a17c04d025150b64e584f113ad50ae0ff920ca85323844718550827b111c25984af027a0f4a9e8c3b9076a12ba981d1e11996465a3b8c2b3163a4c0c3d193d10f1a1dc2a13c1e9077218fc2a85425813e1032a0ec32322c9506e43988750aa147b647e88ff0aa123a647988f70aa1239e47388e90aa145962fb930723da274c5a28f5f22c9505e022807ea2cb17dc55180790c0245945a951ed8b36506c98391ed009e505ca0e9425153a4c1c3008a99063647440cc80772305509637f870d097a195434e541da60e17dc7f58f52a837166c2fb804f1fd62a94a0e831b283550762fb930723da2a847f58aa51536507418d91d0893f19e409a87070e1a20043da849ea84704cc11b9284a84307249ef91871035507e0e48113242237c2a0ec5f71546180454c8433260e2a5c0e3872b01a204c4942919500ee044c2b88a10a837180437f870d13622a8454c941715264f940e48653277a1a7440d84bb100249dc54e5419888e132a7f5c5971fd54b8e0f381e524193d5e1198f56893f127c971843905761902a0bc8bd117e46e2a0ac2ab161d504e9f98aa0a82313d42738a2d168202f40ae818ca81f0d4435386470da54ffe28693ff085e0aac59d4cff878e04d467f540d885e28baa05c09504c5502658c8aa705562d22a03cb77280b10bc5ab5403a1b650061ed90eca7ff2c342178b12a7fb04c469353fb839204c49ed53f98196108609a8420a4cb49940bf53f7826648c29adc3ef25552b261c78ae115fa140c38d92a7062e0d7450f8ab926b62b22967d2cf269d4fd6353882888430f1c33c8420a7c313249f084caa7e72c4c1558b42a7e304c49f7c71f25094fb61aa933aa7d703cc1eb53e988f212da86ac355146d341668283df21a94bbe10086a725dd4f9e4d882ab13814f962178a98a7c70c5c54953e1888a1702909d25d24254d6e06581c126b53d56119822d1ea9398e5508a9b0deb072463486470dea398a027d3dd009d4e869d08690a7bf1c9428b53dd8ba6185a9edd2110a214f661f4901aa7af04fc18a41d783ae4cf29ead187029e1dba953c373254d323e0e0871b09ea4b3c64753c784663ec299bc3232539035606a9280a30f04c43b48237028d1e5603b8240814b461c90e404f809e02949e381d30a6a14cc983860301a61e5499b8045080a01fc9e9c069084d4f46307930ca78f0c8c05252ef871a19e49779334a51f04c49ca5243839a490a8dac71f09e248728b2cb73085e1b0c0989165164d1fae0d184de88431fac210419782621b0a052c0a5168a065c0274dafa2da051a0cbc6ff032e200e9128b72832f17740cb87ed96f628e4190c4f506aa3e12052c7ed06423fec30082b115321cac05280770dfe10c440191ed244a0c6c94748038642165c7a947ed86424f1a250c199167d0c867af8320833304c41e386790942200c40387ed0eda36bc0cc81468643029403b8321055e46d49ccc435162618042188b50a36b0c9c8da52f79a0a4382684cd091f2946d6052807706421cac2cb89d516ea4a14098939886432d0c4e38729086a165c5a383211f1f3f6458e40a59f1e02925e6c4b90b91029605292f7236a2f329d8c2c9135d44560cd9114a36b18045a98b732762013a5e6cf8f014a46d456c92f70c022f340278bdd085e15b470653cf85924f344d74e0d846e08cc70640a59f1e02929e6c1ad06294f2e098830aa793044c67840a5a79246d497b860105622a6455084330396013c0528f5b0bba3fd29e4d1b5278f166c54b53c58e4a4efa9e1c67309414f063e187cea77f072499553bd8e52145a9ddc13102854ec6052842f1fe628e41aa85dd16f54c0e5a189c703924c0a9cec35516554c0e4e38b43163a2cec5a3872908664caa8dac04f0ad64bdc2b68241042218046878cfca23746d488d52f7a6063fee97b8ffb168a0aac58a53038a6a14cc301804f0ada4c0a98dc9c713820abc4e952a1885e3fca5e5c043077d06162188bca809f14ec0c28327009d3e1e39092308d871cb494246278cda))))) (q (q (q (ReplayFast.packedGroup 6 0xd447c2416d968e23f447f91ef02da2df458f88fd11fe47bc2f88b7516c23c9c59b836905a251348cc91f282db2dd41908b46829b328c027814d02da2dcc47988f705a90c2e33586e882db0d840a6816d250e0e04651830911f223ec7fd80bd268a05640ab911d18b10a860e680bd0bae2b242098d83091606320b6c14d06c2328c027830b0896127c35187250e0e1bfc3be854d0cb205b4150477d8be617c4473945f0262507c44a889323dd127e1c48725039213f46518309162a28e45939447026219aca1a834d06d21f3c9378b350f860a340a7875088971c945a288e111c628b48f78b1f266d0c2e6518309009e4efc185844b093e1a8e3358ac88c8b463c0fe804901cd127e38386ff05420d349ea94550be617c447391ef112a3c9c46f42a18e4a1f3c3e5881f054217cc2f888e723de37c444a444b86124ef2185cb4511c60b568f782a18cb22b220b6c34d28a105361b08ca30612013c2f3816d16e62d0c47988f728262ddc2fa8727038e47bc5a88503029a510c5998351073e1f0c9aa867506322c920a6c5030c3e2d0c0e3872707122ddc58988f111ea179c51b8355073e1f1c3e587c30f6a214418c8b25026219d4937830b19d24d544138205029a1a8c3be86450d2105b658d836105aa05b40e6890706120734092844b009e328c150872509fa179c3f6927f11b6127c46f47ed8e4a13f446c88dd093f19d41a893c08897056c98242a18e4a07245a28b4924ee5044a2c416d85aa2c6c1b08ca30612013c3f685f505422cac5a48a3d16322d5c1c681310196501c0b642a18e4a13f42f388eb07120c845148895112604c433a91ef08960aec168830b054228aa225c893112a47bc32d85e72606348c519844b093e4d9c51a48eb8e4a0724516927709ea516216acb1b06c2328c18482d522a6398c18493bf0e0e50f409281cd0e4a072427e804f0bce3fd493f83b9076a237c2e0835111d61f3c33993550f854efe46a83191af549fe0e6811c9feb1c9427e85e711c2238ca088b2d23de4874166881726063fd28a9c1cd11f223ec08e49079206241c08e42d596360d8465183090fda0b54731c31928110b562fa804f0e0e1c347318321112a224c8f782cd0cb64c0c3208a330872503416a4e638e4a0724383870d11c2238c51691ef09ea0b3432d921d2606190440d8b3f087220049984c69868a46641a347ed8fda2d1258dc72506c2328c184804f0bce454c2f885f51cc6508ca21826116362cac58c8b57099610bc815828b277d2c6e0e4927f288a31a433a8b1d06a22c6a93fc72509fa49fc37a8675167a2cc49e0d3552781510e0ad83672899508e39281c92846510c6348675163a50fe1908a289feb50fc59f4e6386120d843838ff5287a0c647315445967a0d445984e63a812398c2ce85e89cc7398c37a9415a82a2cf27fac36106120c64a0494430dea16747fa5443967a4fd61908a30a7ab17c438382c925df51341a2915d82c6098a8a9c1c90e0e1bfc5a28b7b16be0c8437a8c6914720d348a98675287a2c9a1b0d30906c12c7e32b8ac98e0e1bfca244361959227544e8872509fa013c43a8ca313a621cc8f7830913821bfc0e983a70bce275c18b89c30cea0d84191944f05b64c0c4d889c525de27321b0c9d513a21c9427e89cb18d245740e2884f06c2268a564cac9163e4c245be4b1f95920c5c594813116ea13f402788ff19462de447e91ef06122c5c37f81d3074e179c38f8b1f16c20c8ca2782db26062a9459b92ef16d52c7e38f941f254e28ea564cca30612013c58f8b73062e4c2459285f516a2140c47b88f323de2c4c37f81d3074e179c5bb871b27aa0c8ca2782db26062b2459992ef16cd4f7e0da80eaa7ab1c6c59286750bce2d748ae884f26aa0d745994ed99dd20a2c76c4b1f8dfe074c1d3834d19460c2402785e709fa072418b945b0bea4f7c95393090646513c16d93f5163e2cac51e8b1916ae2a9c59c838d0262032c9ea4b1f8bea1c940e484fd0612013c2f38b1f2886487427a940ca88719d440d8817230e511258fc5f514522c1c58f8b1b28be13d41c780cb029e4c0c9899146a7eb1c9493f93f52847510c51e53f58cea0e3439281c909fa398c37a918727ea2cc29efcca30dfe074c1d3831728b60d34184804f0bce4c24191944f05b65174a11942127be2a9aa11c725009e2a4ca2f942326062c8a9efc1c927be205c39284fd0cea5084a22545f91b623648f7545da4fe50847318aa6a8b71c940e48b2726120c8c1b98b7b154628e427a918728b3206c90e411d817a039c0748d83023a0634023933ea8af06d40745419a83212d20b6c725039213f49ef8ff3232a205c0b68750a8ab1964a2852778f6a23844718b1d23de04c493b830b167e0aec9815337967a4cdc58e5453888e12caa28c5d70dcd513e37f835d289a068c1d3544d8be21c1c1a3834903d20b44131802923dd512e09584b6a893175c372544796be4cdc593544396562d8c99bc131283d4a1e2eb861699470c246519337250d50fe33993548c3b06b430e53378612328c99b5437864e3feaa15d43f167550762a38602a60b1c1c1b39305286e062a651c309283a18147fd8327194550761928ca2a7530724634527f964a2c8437a8b2a99470c2465191658b2e49fa651cf5f0dfe074c1d38373061245941918ca2a2cb1bfc0e983a722ca) (ReplayFast.packedGroup 6 0x13c49784a6183ea29461bf8286941b079c0f1827c93cb04940c949df8e3645ca4edc4b925ad14062808673235d222632c8300910b139c53047e98396145a3d1c5df0aa11dbe38a871324fe482411046c182121172310c3b7076610222d3c1a30a39116614584588b2b0d94180441fa6520a02185c62519a10ae61be811b031505be0b7804f0bb6185c0b741cf876e0ecc206416f809e0ae405d81cd02de49ec37f841f190e4b348c692250dfe013c0e789db061627ec4fa92a1069a064220fd24705733d7c0b79337009e0ae418e89db13be165c4fa876f13590ae60b793370b56088c02785e70d82180c2bb8a51135a283444489dd110a279450489fb071e19d427e8725038a032c21785170b2a206c40b88510fd2209c348841f0c42169c3bf87a30ede0ae2528c16f06460c2a4fcc435086227e2360c16f266e013c36089ad14120c8c4fa876f8642178c50746c182de013c641830b8b2e277a15ac28b00c20ad20b7cf5f009e07d45ce8323174649ec185933700ee013c2f383190bc60c7c528813102de2f7454293ed184505be0988675071a13f40e49317227e1d9c3b487b3104e206c992921d0d822f945468b9b26760a340b7876e97470c8c18593371746013a609c4f5259d2e8e2f190308617013c0fa830b173b0df405d827d039a1c1c52388f523e9291e0ad8edd068d0c2e2cb832324f601dc6098a47173a013c1bf87290e0e1bfc907830b22a52e7693d83231826291c03b8319173a4e540988ba2a77b07d49a4c37d050d47d638a871324ee4d248fa535182c64d429b3c1d5246d4d7611e8314a693025c93b5337809e07d497b8281050e4ca61b29129081d4c160f48105223926564ca895f055e2482966c5430a92180a5f0c727073d2ede1da92cc94c7298c5db835317c14bde05f804ea5df182485f4a5197422ed4528832117614bae30786091cd94b361db8c87250b034c2135031a0622f8a18fc7250e4e2f72169c2d3063d49fe0378b3ea4fb112425950eda1da39961f583df1cc90e9630783a4a4f7341402750319826291c1908c26973b0abc1908b9c934b072c0e281c913493fe6818828b1ff149de2da8266a1db39a41f190eca33339a41f490daa31f073405d80e2a2db160c1e74fe9834a3fa24efc9df1419328e2998ca2a2a72f5c1578b92a1df2f9453283531771291e5238a6693bf27dc15789de9feb11140b48cf69fc701cc6874f938e1a3e4a4edca0913b627ca7c9c4b708960ee42fc49db855e276a731c1a527bd349e4f981c114c5348e0f381e30501341605f80e6951716141204a47948e0abc5454cff8b2e2f72651c5350c05327e383870d0a961904227802c990f1504a0e4b3f8e2a1c1c38986ff167d304e6108bdf055e2e625e4c7150e260236047808d037901b603683d2970f167456c4b678b6a098a5a8c09703792cfe8e78220966f10bc4a74b1f8a9a117258dc3db21dd2b260d192cc946b4ca426449cf979210bc5e949c5804a04a2483c447099123fe0e68d83031923de08984f70e3e50ca47ac1a528ad195e32b876691cf13cc9ed48df82560c5245fc4e902a2451a3f6c077028d1bce1dc9341130d029627a80a51f251a8e2198b868bf71c6c0e081130bd3191c0b6449d838249ea225d419096d0d8603f804501d10c7e0d281a30e0e1c3432082f702150c262a6854b05a60b44975802c829b1964a1a413d8cb2190209ac5fb0bfe1c341dc94272372079418a404f809e0c9c0a6404f91ce17cc2fa85f1029a0c24027870d06c204d42259413063e04f2225c4bf269104f65a88b1311d22a84592813d04022d9c99a867919fe1eda09ac14d061217a41b088e70be617d40a68309009e237c22594132692075425e869924261fb41e7887500ee0f0c3be88f50d4604d41558b3b163a0f1c100849d08d23f8a09ac13316162c3409a8b068d4704cc54b8a99152604d60e38679028e45b409a4361829a0c241b085e9a7ce0c944e3436191ce17cc2fa85f1029a0c2402788f511be22fc351865506c201e42f482ab163a04c410092850de6349a2f4cb0b032e2c1a1b0c1c9152e3d6c1a68361159217a247ac31b02991a8e351942891e30754475c4bf0b91239e184814d11be50da40ec42f078e207428b48df864a053240ec81d24f9236e01083d2917f4ffc9f248759a8233f23f6cb3f153a0aac5884421819610bc210477d9a0a4bda3b8c40719f91a8e35185511af62352351c8d7055622fa32bc1510ea1127e0998673038e1c9c1aa885924621f1c4008c8685430704150839e8897505454d43618be21c1c16892ee85ab044c0e3835509ee2164150c7c70f961da43ba935c829b3d7c0a6416d826219d49d0414d99460c2402787070bce0d840a689d3138221cc43a89d513a2271c2fa91ef0396272416a816d13460a8439284fd071e275c2178517102e1fa493e83c5078e27342238d510b82273c4e186a5193d05b6439887523de05b458f89d685ab27444ea89cb05aa112c94389d68897271c0e5872509e2144c40c883b281e510c4e242d593962744439887523de271c4d184f302da275c7c286591346175c3b8416d8642271a0a6c36119460c2402787070dfe05345bc88fd11fe2dd48f7816d14760b5422586571825112e2fa8b55168e2df4a218b3706a24af216ac16d14762dd45b09287168e2df42789443166e)) (q (ReplayFast.packedGroup 6 0x1c725e8cf7504523f322f3cbd314be13a45e8433ba37e102a09ac1352506210a09ad245029a04d402485e3282505669ca86c315b104d638386ff026a1ba209ec3e51dad04d60a69245067616f435f85e7069a0dfc1c0837505b60bbc09a83b30ad6012c892852b00fe11e49418401004201a409e895f250a46e47fd815924760f7c7e482291ed9488e1ef9066826b0534922833b026a0dd41bf8ffb0816108c4d5439b828e488c1cd44238b06108c625524b80ce4b3209ac5ab06d20dfc0a69245261e099416d83752506177409a920ca2bb06b426f41358bfe180462587070e261bfc6f483110636457426584c9260604d28afd15f15452ab65558a13069e2ab276bced70452492a7c8cfe104523e428f3c175236545a6951916923cd504e2b681fca8235044780846f1de55046239847120bd0cee941833aa81f0aac1588b90a81b3dc41148fca97933da41148fc4867702fc9229309029a011403f80671086019419d8ffb00d2101c4d5433ba48a03845e4871501be1c4c0de833b2869501e1ba92b8a3d30dfc8f453ff85ba0c529f6c0d101c548262c2821a973f04cc5cf4e09a4120aac1588b969c0f381c7045173a2e62b5a4d9c9bb136a0abc4d94aa9956e2aa41578aba8c23184493253e9859247ca9f3c11305414f965498aa113624c3455253df8262239e0e2811311cd4f6e71882351ef1457e8af8a9896672ccc5a152398c2248e29ecc079028d4f5654b8ff3154148ee91d868f24a710c421a8ae0a47748ec92953c18b3a166c6064c8b838e322a9dfc04f1c51210e33586610995184642186109a0f022c683533788962d12598cb3d14620d3c598523ba476454c50f523ba2a648ec56b5245a48a039a50ec4e514394ca60f381e304fd381e11b82331c0d4bde5578ad3055e2baa96bc30f06014b3e2b2908aa59b161410e52a588fa366a8c0d1810aca159c82f4e3b8c46189471d4e17a10a11d477d4e09a54a385c70452a5846a08bc7a752a3a3ce11b423a90589c2f08d41148e16a4ff20b493dc6230c9d492e7cb8ec708da3e7a922d2f7248938b683283e31c59491692287070dfe389c0289439224a19a437252458bc6101c0278e26a4132f741568b8aa3432b2c1a78a20a2e72bec1578ab0a2bb0ca42e084c89c4f389c82ace2b200b0fa482b4e2787ca0fac7134ff5862a0ca27f1ce63159203ac67b806c9c533f8c71483db1c4d3f8e1f183e920a9387e71682351ee9386e19482db27ad349e3308cb699ff33fc70d83e51c3d33fe1f593d8990f321c72283e51c95321e1f583e9214d2d9e14e8b66829b053450243e7a0ea38b41f3905a986f02fc53046c185c21b9a31fc63f0d812f7e33586e4976f11a49c449aba412415c1ed906092bf26ac4af4a058e0e1bfc50241f783c607dc0164a8b86d20d2251ac4cb13ef4fa4264495f934a349a225d15d14710c260a884e918c506168d084350309056674e8f7120ee41ec77b90730aca05d461b414da5060564300814d064e178c02783090bfe312c068895f0cd6112a4afc3b309961f22225c029286a0da411e9280861305342f18327009e056430085ff18964b8c14485dd2506088c38691b90cb20c2447a844b09923a7c832823d047e3f347ba932700761e343c081ec861301f406892e30e2a1c1c389870d015e038488e8309020619020a6c15901a24b8c2ee85e301ce101c057814d0c070ed467e414d8c0246e40a6836925023f8c67e41598c06175c0e68381017a4d14922815902ae316464392cd22391f2683283db20b5180e3e48603047e039a3e4c60301ce01ec47a895f1a1e0c9c0b787c9108341d41ef90648f93175c193816f00f6343c38685e325060c8c2de85e70996132425b84790f9227dc67f8b45086a21023e4d2090f91257e3018d830b56178c2eb8bb70bba2f7c130924b25060c8c111832702de257c4c6ce9f1eea40144c0c55b0e39257e26584c90cd650d41a682db260617e44c0895f0b2e256a4c0c98d1fe6479421a88b509d226024c6d173131904f6383870d0279180e30182ed05ea50d2301c60301be03842eb80af080e17742f192830b560c9c0b78a8b02de01ec5db87150e261c349668d0f223a03e40818b3f099628d42494a8b976e2f7c54584cb167f41d41f2905a951717f4335943505de3fd2301c5d7080a177494185ab15160c6430180d3084e0c9c59f8240a4cb1cac1d1478381e21e0a308c72b0c2145a68b48ef8a4130f7c1f29054a3eb4a948bb517b81fa04a2420c5e713ee33fc4d2872510822d125efc3691f262f7c0f485f897bf0da41688f9293ef27dc5f18bdf039210d48a9c72910811f264d587c91356454c5ba87cb0e5a4a8a3e4c72719e61f2c95187c8907b072c396851722f648ca3e4c5e716ea1c9c1d187c9107a18445b94b33966628da8aec34f16692cce1a78b32967f49fc59f92d49f2747cc8ae91cc967f07942c28b3f0c0601cc7c951738b2e26228a9c9ab07461cac5bc4ff581a61c543898495092613249798103094e3fd24d5c9a5038e070c4d5513fa27e0d441aa8a56a27f2f0c1a78a88a06302fc2064f5f899611242644a358996132409c8a3499a31a9c0a78cd09dbb1a940a884ef09a5334693286d497f702fc64847bd9b3e1ef494d4bf797f62fdc6104bc7817e0a1a5d1cba306a20d5452d4ba3951e0d3c5e34b9d8c8e) (q (ReplayFast.packedGroup 6 0x2ab2159c0b1014231ac02f800b1b1e34b4118870b0e0606a40d88397044a331c13482f31ac632640c582f502e6364c37386cb149102c60058d2d04621c543818395072202c415582ad040218645d042458ac237446f340b1814231ac1cb8393225235f40058d8f016208366638de700761d82058c00b1b1e0284635805f04d2358c10680b11a9d08361c98395270a0ba41738d851b261b1c64c40b18162017c1348d63072e0e4c8948d7d0016363c2d183af046207743858703072a083417f8d930dce1894365916303ea081455f420d9ac60e5c1c991291afa002c6c780a118d64ebc2d183af1a5a08c40ee81a903620e541c88c99031600e407881730f2e1d4c3ad87431072080c2e182af149902c60058d8f0aba0bd46c940a19a5a08c402f826b198e08940058d8f072e0e4c8948d7d0b4631d46d6405f8016017c9b883931fa5017e0058d2d1a2a504c02f8d6305de017c6b18d8f05da331c8ce808880bf0e5c1c98b0907222c2c3858703069a0d441968b190d82353a005cd2d072606a40d883970722017c1a6800b26fa3454a098b0b16120cb41a78d4f144e0b7ca29885a8017017c696800b04da09e468a941301420b746a740a198d60d341c981a903620e5c19682f31932062c0b98a3e8017017c696800b282609cc6358cc7007608c411281ed0f121d6405081791b190286663803b072e0e4ca09912919d635f2005cd2d198e017c1c98397041a345489485b104e635f41338c6b010a002c01d8231044a0d341c981a9072e3264058817303da028451f400b85be353c635803b1a5a08c411281ed0f021e34076824500160bdc3128d92848b08c4112803b03da02863c287a50f121d64159834f0141002e11882c700163402106cd2d0462331c112834d048609f404f885b0112353c19682f71b26159431281ef0f0244c407683570489017e696823100be3114115805b1ac65284a098d1505da331c01a82ef0a42022202fcd6300be09ec8fd405f80ee358ca5282ed1a5a358ca509413072e0e4458593af293e08c4663803b041a017c19389c126762c5aa52c2ed29470bbc044549f9a5a08c41168d632942504c1cb949f18d609ec54854a184e24df2a4fc09f23f5083668a823128260894106541384620a2c68a53f98bde4fe26e0d4131cf205dc74b4c579b820f7c1f58c56a93b124c261549b886a2d4aa4cc085277300ec9dc4d258aca349493d549781e611b4291c62308811486041820da92e148c290820d0491525e0f88d1d0f0214a489882489a3b34740f854958e7a1852a49d2cd01ba445a331c4f5038a4bc232bc6570285194e33186530aa152460e680bb032147be8f7861aa37b0ae48de548582ca5212a33c04528cd523e39b87310cdd4a2e369928b17c119b63368550a91b059c35d8346a91717f41e6842aa91306a428e546f876e15a4a37548783aa146aa42c16100590fee1fd84daa51b4a341cf5483884a109c38681b5096d4b6621284270e0e4b62a40c0bd0815138e0b384e2a8ff1b542de840ca8fb1ce428e46b38d661adc2a8547b8bea1f92a3cc56508ca1b3493d54498e625122a3bc0d3085551d606991bc938b00544e2547381a61f92028c051224951c639c8518a8df16bc2a8546d80d2126e024849aa8d714a42df5469803e04a2a33c0930059519607f802c858b18b4162546388c64e22a30c5a307e5091e2b382468a2b1ca428a511780e65182110d117044151862c583d2a337466c8ab4bd19eae2f4297cc33d25f14da62b29368a8bf18ec31b87168c6318c43178716a8bb189407b8c330f5e10fa14cc0cb0531516e1aa8308a3eb1cac0e5843523e91e8e33e867b0aa1173e2e787a2a8b319fc25d869ca8af1cec30d5331826619cc39383a30f8e1da4400885119e24cc42368690a78704cc9e154558e5e1b92a29c09f03150dee1bd92b8a8a319fc25a40c1824203040c9544f8b5e0ffaa26c5870e2d45b696a82a90c0245b2900c63d005a480403382a89af315a46bc85e4a88f0edc1d985470a7217942044e179c2e416a46dc54311b501b629f806ca88b1254247865b08bd5046a08905d211211d477e54438a6614f42f2543995da165c57543838706178c37642b9834e06bc05d81f90572048499f54378b5a1792a19c66b0dd950a60618192a84f07ac1435423a2324122a0ec66106fe1bb2955c7270f43072c8fa4297852e4aac3f787a0a833168c9bc4a13942628841578a16a82b0d4450a541382ea05e4778540d86e246a2796cf2507b63cb27b6cf7107be3db2560ca1715ba0d4c5604a1d943a2bbc2738ae6a27f0d445464a63a27e298a9b7c29d24954c66394871f17c91a8e15686a2a2e7305c61184ef150928762798a1c9c1338248b9530395660abc56d46c780721b1a545c6b115151a063409452863f1c8c18f52f58d5e138268cc6811a31379e2b08de6a59b162c97a44558272115220dc50308350f261d683c8825b04c409652a380d24c6291fc585247d49163358492a47712dc2644a0582e61d5209ac1351409419600b801f00fd40ae0249412826b175c09a8a0496432c841008b0e9fdf2a8454c8a93154a26c49b78aa2826b178c09a4fdd9eaa50320a6c22d1fb9006600c802100fd04d60a69245026a013c7e6d07507be0f94832905b1f9301a49884ed780d2343a5e9cfab1fde3ae4815855b0452) (ReplayFast.packedGroup 6 0xcb41458a3e80bf045c6eb81a90e0617240538d6d022a347c19681eb057608c41c981b1072a0e5c1c88ca70602063c0bb864314aa292c52b8a3f00be0c1c0e5872d05160c9c1d1808714b5045e17b8117006a04346eb81a90e0617240538d6d022a347c19682310e160e4c1cb83911bbe1ba43668b85177a2f0c4f6828b0e5a285208bcdd703521c0c2e480a71ada045468f832d0e160e4c17b8ddf0dd2189441f85650d9a1e1c5e1882d0f7e193c279835a822b04540538d6d04620e4c1cb91291b62045c01d8c7704e6376c69f8561044a07bc3c2883319ae375a08bc397072644a46d88207022e376a103c397072644a46d880a71ada08c46ce8c771a7e08940f687890eb2375c0f9c0850df1045e05382c31ad904561c98397022a347c9be912926e2376c6d882b318ed04560538d6d04620e4c1cb832d022a2c22053c2ef014e002c0f98ddb022e0ebc1724117822e31dc1768cd903e6376ca508d1f0106029c0058ca7007e08c41788ddf109215943c087430b520b920f9c207022e31dc1768cd9194e00fc1188393072e48642b0878105ce347c894826104be36c42d08081075e1d0c0f942e785da336408b8c77046204548ce420785da3364653803f014e002c11882072942347c69f8225051607b43c0913103be0b962008db0840f045c63b82ed19b2329c01f8ddb243215843c0828104620e4c1cb912905e236c46ef83af0b4602143a14117814e002c65382ed19b20bc46ef88490f0e20b408b862510d2375a08bc4071bb5029e08b82ed05ce356c1728ca7040e027c0538ddb022e4e9c68f8393035206c41cb8d6d031605cc1968a2b147e07d402f42e785ba045a172c2f3022d081e0538ddb022e31dc8ee823f07d2314a08bc20719b2045c6eb8c5d05fa329a103cd6d040e045c1dd82f70111081e6eb8cd9022e010c2b3870b0362455ca318c5d0f12372c6538759090643cc27091431a3d045e66c8ddf022e159c021883f0f121f5c6eb820588de375208bccd9077631dc044811705de35b208bc0a71bb60e5c6ce8d1f022e356c021883f065a1e0489891b1080a36c208bd3871b96045c5db8dde822f4e1c6e583bb10b6159c32182eb194e18d423582e513d235b2053c1171bbe029c6ad82e9270e0bac66c8dcb194e11ac9c440a7822e377c05382f519b1029e0538d1f0abe010c8ab87851066081404f83bb03d6022408b8ddf17820bf46b686cf1bad08160538d1f18ee081c66c82e7040a35b2173d37322621e0490c420798ee00f40538d1f022e377c10382fb1ada05cc17f8ca6840f08c49bb8753226204546b040a7840e029a161d39b1bad081e01e804318ee34dc66c40a7840a35b41cb8393225236c408b8ddf0abe081c1618c77014e0bfc66c40a7810a168c90c92490f021e243ed875907e6029c2668353090614946e542c3872e0e4c8948db10b4608c469b8cd91a7e08946d6860d1b75081e1028d6d072e0e4c8948db10776329c103809f1a6e0222103cc77010a05cc053875b107244ac6eb4205822e07ce1788dde822f07cc6b6811708ea0bbc65341f3840e3364021811708d2372c9c38d5b0c4a190c2af85bd075608c40ee870b07261c0c1cb834d0d9607cc37387810f0a03b44198dbd1b62450c68f85a5065a0b0c3bf82051709081e08b847505e6329a08bc55f07560e4c1cb82071a3e44a46d885a305f231dc01e87a7010a1f443ec87d50fb61d9441683f307e20b9c65387f30b4608c40ee8c31070e1d0c6ad93871b96188c079843f24f613441e4877f0c9a045c33993c30d8a1604402474381da077431280f10efe1d0c1048c3285cf1e2c11881dd243233641738d5b0c4a15fc3bf42f99a6e4e2466c420785f216942af8c3104620e1c6538d2d0f4e4e2468a8cd9040e356a696cca70b4a157c1dd8c3104620e1c42d8d5b229e3456078862500820eac0ee87d10fb21f54076877f0eca00444168c33058e160440a81170c9a193c0a7833303824b0a17cd38919b2157c1188d15077e34fc145912f226220c417c4d158fa620cc17cc5a5105e0be46b642078b4a157c1dd83ab04620774173938710b6329c6e5803d01061e9c07986230fa21d0c898877f040e3582675c5092559331e0689242997b11149a046398c720b6264cc0d1055232448c180b91b2d31ee0688bfa98eb05749a2416182c2113426e4c6b83aa024c21486ff0e2a17f49798518988b0d9463d4c39839a063a616c04728c90e361c681310ef11ff61188c39045632f223bd21d08ee1ff440c43598e420544277835897431a0c166831497071ad49914b5183a644f258fc6dd0e2d2afe904861a955b0dc495c4a4d84be02545a842c38c4a0cb41614a15828a071c965476186fa5242162c0f705891b1e0e393308d83429c1ef90a48c2b00ec29245c38816513c2094107820e2c7c95b4521a7a212cc0de80ff267d0ace01d8c2c84eb42c485d8417216909a61cb873b0bee1c5a106c707068d080e95b818a8143080c3a1405f84620e4c1ca8a150402292a005c20d10b6353c6358d2d0142504c68a805f0016363c1c987150e060e5c30a860917060cb46b1827529450836050805f0016027c058d3b70501028615980a118d60e5c1c991291afa017c0058d8f0162358c134820c81630acc05880a100be002c1a6828705e60d341c981a903620e5c1c8818b03ea)))) (q (q (ReplayFast.packedGroup 6 0x19b62b4848e8ca7096c1cb89af0e821c5c97c86b50cda0c022d6c22d1ea112a6a2f845c86bf0dac7fb4015895216b464184a90b5a2964034807f00924c3ca0b8015259a01dc556835f1eaa14342ce8bf686bf1434347835f06e24eaa1afc1d306be0e9c38c83170ca63f644dd85971379194e55d8597157916b6254806900fe01249879417002a4b345db8a1d0952176c52c801509522e1c36289b3143a01a4a0b92cd00ee51d447a8a130b5a165c986865305862aa48d08b0d14b70b2418a45ad886a2b642f183210b592876034807f0096505c2094653a44e0b0a254d2cd0ca6201430b8a5b259a005432988050952013c52c806900fe012c023801920ca505c1da80d305fe48dc2d788f50c36073450e832917422c7a50ec7310a1a14cc29f948b0992477c22f9445291e287454d8edb2225296e96680150ca612a452c806900fe011ca0b8c9507a6161c52d4ab18946124a52dc805009e186c3988d830a1a386c0fc870a8ca7013c03494170722074c3298ab10b0e2bc2329c0150952013ca4a8c6e8953005402792cd0952194ca4a9161055a167458b46538c2e2012254d2cd00d201fc024801514b2143452d8b97002a4b34034807f00922964027941709520ca45868805008e0f3470d85d70a1a50246c18fdd03f210bc3298b3a972f0054966804f09520ca44028019076a4e3c625813f05fe2e842d78b1fa7ba1542586c5870d124e3a254c06900fe0124a0b83911562161c9c784a917a12ac60e98ce1161a2ac42998af0961b074c29e8af1a46e312a558cab125221792558c735163e468a52cc06900fe012400c9417002a4b341da8a5915622e5c1e985330a7e2e645788bbd161a2c542188f54977b0ab48b04b99809e2c4c15582ad16864a445b94b9781a64d9c07481d327e52ac652c8069282e2ac49b38aa095632964550806907a614fc299801500320ed45788c6e94b301a403f8049261e505c00a92cd00ee0f145588b8714b22eda578c73b23dd29669b38afd15ae26e40e383ab14b22bc2558c015281a2ac457e8597155a2bea558c015281a2ac41568aad0b3a3082558c015156250345cc83712572165c5cb4ab180d201fc024930f282e00549668b8715624d9c5dbca5919292e1e034807f00924c3ca0b8015259a296464a936714b713245e84a5986521a241128e1b05924eaa347c4350d1d295e86d910708ea3ce252ac42f1685292e0698bfa93db0d449a746c5a6062c02329c2ab144e0c8458945cf89ea07148f8409981320ffa1b0c5870cfe4e3a0acc5b9067a099a09ec22d04663a2a00ac65300d20564069801503a60d8200ac15901a601a400a91c900fe41940258699027a12ec1ea85830fca14fc1fa92ec827b005434c815900d2505c9b3807f0092012c8e492cd0986128c09e8159002a01a4a0b93670d36034c07481a91ff651d4704831b00d2505c6c1807f009200649878ffb19c21b1409a837f050e173c9d5413d9eaa04f42af46c580ee26cc554928f0d8905660348015259a325403f8049097a01dc1928e0914963f744d9815902620c6c55440158ca60c9400a46538e6e186c2c0c5f51dad0056034858100fe012c0e680e11ff651c49668653002a17441fb9030802b01fc0248ffb13da00541b2828693db51c403f8047009601247048ffb14aa178c21a8bd10d8b284c2d6832115b1194e034807f0092012c023868d259a292c52a86c48b034b3403483b513da23d407480d3019a236c64a83d30a66160402583c30ca600b22c0c41328e203a40698a4b019a23d42c08c2d14ab3fec03f80491fba26cc5e98eb921b63eac79c82710ab21d54089810f13d242ea525ce09085e061421a8b8f05561a3a4f6c0bf1ff527ae46588c1055e23122d6cab516060abc56e45ab8b5616b438b4805900a3fea42dc131262d173e35883b525521c5c2c385ce900b013c1c347d18bc217442a8448fa37215442d886ee89071254241848e8f270df40c9477f94ee2f546038321181d1d0e2d585b124691c2e5508a9714220c8455346f9a1de1be452c835517891be61a7913e8d8b44147d58eb91fda203a33cc679026636bc93946538cfe49f2324c55b0ab215547ce46358c1e3e9230cd11925dd09262dc834680130a2c2d28d0100120922308c8330b89160633f84b28abf503c5c482ad17a90fc62d883f08a2b189416344838c6651ba1f9c26b19590d5e37e870d0c35092e196835704950fc664e8261012a0aa21e4c5b104e617921d5c1331b5e4f0a1c3c0d105510bfe069947a810f1a940a8808685f3175c30c42eb815e23d2174c5b104e6332a173c739097a1462172c65328b10b0e2cb8b86844b1a249eb420f8e661722103c047197507ce10782a8822f04c49d293ca822b0abc30840a78b8e1e4c8d840a189de1922043c1c509d2145496084d2802b0054022804924bd017e02f8d5b010e0b7c6534087810e35b46eb805f1ab64e1c6e5870b0e0606a40d8810d02ee119c0c780a119b20ba46ef86e9092227aa050c05f1ab64e1c6e58dd708ce021c6b6817701e600fc08c8763109651e41708dde810f017c16d8d5a80bf017c66c82f300be33640538d6d0462077438583930e0606a40d88395072e329c0788dd7031e05dc0438d1f22524e9c69b8db11bb61bac63b83af010a1b3c01c81f314a629240508752810f08c41c983971a7e) (ReplayFast.packedGroup 6 0x7241da83b70772207c673898725ce136c96c814b035a1c144b68ce9096e04cc4bd46218e4a0ed41dc862085f71c940e483b507720bec310c691188e19d445142fb90aa215c40f87cd19ce0e7c379834f129509461d983b704a20bec0158321083a225217dc2fb04a21c7c321850d076e0ee433184db062218842a789a51fce206c40c882310a220ec3e686d1116e260c1aa89648da33b54457462187720edc26d84610e3e190c27e86210e7a1b44446888110e221e444586a519ce0e3c2f68817104e1e4e33a887a8da30ee41db84db07661c7c2a585390a8e15040e4921d103220ec3c9898323da1a9436885bd20611e4e0e4921d1036214439e86910cea0c5c350c5971271188632186a10c41198e321850d0d3e1bec3c992e70622198c1a688ef128a21c2477c6430d3e198c1a686fb0e3e072490e881b10a223bc4a2c355233e153a477c8b7115f1a4444cc3b5077219cc33a8abc8f271c1c34f87050e3e13f41da83b70772052c0d681af096e10b43c984f510e222dc44c88ab114a07241c781330ce605c23c9c3b50e0a0ee40d684b70df61a7c32186630d42153c7f38355103622dc4558851188d1a861a6919e82e317bc0b8462187660edc1dc86630d3e1a9c35286a109b625144c188af11020d74647810f215642dc8618d130881094617d8643021a2cdc128841b821a1e4a128c2510e3e152c29c85470a82506c47781c90d4a487440c883b0da216f431042fb88c2106c1288125163e2cdc78e837d05f6252259bc25109ce23bc3c9c0c30f252c7e1288b1f05ea252258fc34d285125261d988ef09ce2c7c794441b92821224178841a8cc7198c97881c910e1106e38f850d076a0edc1dc89491e2a3c4c6498f191e3a13d452c887125ce136c0e4814b035a06bc382869f0e0e12dc21688ab083622924a4c6430a1a252418883b51e5e0ecc1ed8f28963f4e2476549498e3e0ed41db83b909c64b9c26d81ad0e0a12dc4a4835310e222dc58f88aa92931c7c4a4887d12862c7e339813303924e8207bc62d01ed2c6e1c4838f00562472556c5eb0bda259c377891c92ef070c0a8817e92cb1a9439086d292bb06cc38b42c786560b1a07bc0f7065a0b1c89191b0839f027c0e74959a4fe20d24aac15b068525064a083e5076a50024a9c3e52805253e1ed8fa292830ecc1da90d107be436a49fc1db0ac2168c997915691c7159c63248cd87660ed488d48bf8b8225da451c93f0b8225ea401c50d00460ecc00d83b5100601fc88d88a3119a165c46848a3876a0ee4264801b004601fc01591f90a9e074c70391ff05da02fc1d38fe9163d200e191854e86df032c45f40298052151c959836f02b6524413147798f7200a41d980bd0b85153e1d983b711c6107605f840a805700ac663930712ca1de44a086a71146153c20e895d0dde253c4018c7b017e256421987bd0b9e090c2de80b090074c1c4714779a60e238c663802b260e153c4b2841d12ba228c377894f07720edc2718955049a0d9463d80bf12b20a0c0e284330b7a3e822a7ccc700564c1c4b288a301a20d341a9894111c649b412682a30e0e0d14164854f03ea134605f827c883b00ac663930712ca228c20e835312824884471441d998e00ac98388a3269625640e2921f048625941d983b7077210746cf87bd103225043b984e312aa3e8462885bd28491076983934b12b21bbc59b431194b22ab445d402b998e10743dc91a306c600a42a3837904ca48d438980d12502074c1cb802b076615041da8169037a0c4411e93be883b200c66388a32506256431086ef129e054427481c50a060ecc1da83b9085e144440b8823170e175c4ae85eb0e522c6c8728d8b21a6134420e83c7104e1de44a9867128952c6e21784e9076a2c6a5c3c4e9076e43da5bfc13524d921ee18b887a963f1bf425b4b0d876a0ee40988133126a2bc62e08972955b2ab44c94abd913a17044554aad89d2261a554c5eb22a5296652c84ef09ea25fa52cc8b309ce22ba50ec1250925200e4aa87b9876e0ee45bf46ef8c020ed41db80dd08591b1688790e708d2444a347c5d70c4109460ae92e6841f12e4107415782ae046c0c742078392277c3dc93ca802b005410382510b021a3c89d934b222e186c3a7873d0e6248dc0e6870a8c772df41908a3a840f0944103861684d3524c3774207802a0944103858b2275081e347902b002a18ec1288581072e33840348c4b25ca480c89085b106062c3498782650d8a0ce419e820704d201fc02582f1046628744018ec907ca3b1a50ecfb107ca3e7a401c8031efe0f947be4803892e03c43128c3301da21144018f9909461e447cb846128b9200e2ab8c488e9f01a4a0b46c58d1e005462592030b620944987826518964b948c98069282e360c8a283468d1f09442ed861704a1194e1a88b9c8c774b549728c9484a300543a7839719c201a41da807f282e00640689307008e012c8b689b3222e162c91f912124064d9c586831b0ca60944347828714a20bc43a085750e2e154431d91490926132a347c27125ae19b4347865b1005194e034801501a226cc890831b23262c34a0b911726ce480c91f858b22da01fc023930f0e9e33841da8a1d193a360c09f930701a20064832930f072e4ec432987e50e82132c36284b293674b9468782a88e9f01a43a746c58e2e135c254468f8c66)) (q (ReplayFast.packedGroup 6 0x247c39581e903c60df43318301024a21dc48a81c710b21f1441d86d509e213ac48d89190186369233ec65f121e19f4492868f06aa0d4444b836b12191a3e0f181e70d1e225c1be80bb04f91a3e33e89250c86197c487869112321a8434746918cbe243c48f867d124a190c3958421121a1a9c34886d30d4321843e692da8d23108448686a70cbe243c0e1872b071213d427b891b122a333433389131242140c2f58691121219d441387c31da91a4632f890f071207a40f28225122e19cc41387c325b51a3e277896486d707a40f3836b12a919f61bf81e303ce178c13f466383c6079c2de80c30509197e46a837111aa13460f181e709a110860b38420811f006c0698395027e1a249ae8cf7260a023c07446578db21bc436b4653803646f2301c67502621da43da885102864f2c348810d265917be25192d48b730d1c1a185b91959153e25d94508a9702fc8d645478e1a1bfc34e45418cfa163229cc721198a0e72287ce3b1c8618b4738450189da13dc2798c1a89c737047a0448d9d5242f40ba8f16884307a40f386bb06950c265748a1b15a60c84577419587b60f8c7224029817e23d2011c7290611006e01483270046006c03f8194883b17bc210426f84de4be220cc367039a02f48e043b98d620da432f43b783ea2f1a1dac4ff0226195a1d9c67527510e3633a869085f71c14374425193da476c7f341f38d4e072c32941718a0605c20d6c72727cd02962f18a60805325040528029099502969a5928304a100ae2f19432805300a40f9898f071a248c01582fb111a0724052854b0a72151c2a091ed1eb62dfc1cc8029014a06b44b043a9826a0e1a1c6c289005202942a585390a8e15048f683790a9e0e3415582af11a2265c0b78731258d0e3617d80a506f2153c188c72d0f410bee01480a5076a0edc942896b08661a3c4cb402980521a3c0524029876a0ee417d85c103e600a405283b729060c4439287b9071a4a7c287888109d21de4438438d87660ed440d876919fa01dc1c6859711150e3642d86a086f70dd4374430983924652014c309014a0ed41dc89730b8224d444180290b2e262a014c0290382071c459837b0a9d00a61db82ff12ce04c43dc897f09fe2c6c1c687b3264a07fc89d891d01961d440a88153116600a44a3438d8f860e344a383a9035a22ca1d4d4070a9e0d3c5f0438d8a9614e42a385410d6219ac8f488e8862310bc21a89688613125c17dc0a50cd607cc1d983b9099212320f9d2830149073e3928ce6835b0ecc1dc866b1439067e0e680bb27d9067606881f2825713d48f240c78bde2072052c0a50256031c459854b0a72151c1d98541076e102c06188e8832b0ecc30140c7814a031c0958992818f02940958883131e031c48e819d12ce032c2f78194833b0ed41db9284818f1c6c0e08b0d10de0ea41da83b707721bbc015896706aa4b6c281933b0f8e1f2c3e180770ed21dd43e087bb19e2043c088819f13162ab40ca819d018e1d4c0e7897f09c6136c4a392e70e0a4d540d684b70ce625ca128c3b3076e102c05f9446839f13bc8c487970301067e015835502d60edc1dc921f0486039c94d809f128e138c188922f12fd065638d81c1161a2c6c1da83b7077206544bf92e709b6052c0d687050d3e12dc2808972832b1c6c0e08b0d16360ed41dc84ff0d4a05440d092bf105624d43398af082570ecc1db841d2696511a052c30905f6106412880a50642153c095898309ea1c7c0e2921d10361ed43b4831712624c9442d822f06462322095c4f50e3e071490e88190ee60ecc1da83b70772138c24992e709b604340a581ad0e0a05fc25b83531aa6250a052c0a50642153a052c12b069a13d438f81c5243a206441d86a50daa16f40a881cf014904ae27a86a50e3e05443688399005613d438f81c5243a206c3b4881f104613f40cf812b032a0e3418b890a825713d438f81c5243a206c3b4882309fa0ed41dc838f032a451c1c6812b0266467c37e84b7062e24b20cfc3990056198c95c88fa832b067c06280bf0fda0652368c3990056152c29c85470a82248c8f6838f0da2032c641896a8da3071490e882309fa0ed41dc9147071a04cc45f893a8cc7235c1c785ed105619cc33a943086130bec20c84f50e3e071490e88190ee6207c12884fd111a1b4444086a502a2198ca2d83090056153c1a6887925720e3c44585ed0f2620aa331c663069a0d542a792b91005198e38f81c50cc60292368c3b3076e0ee4271887d09260d4c0a7810d02fd198e04f84f50e3e071490e881910760ecc1db817328fd106612883b30772106450e8870883309441d983b90832287445b441983920bec38f82510a1a13f41d983b5076e0ee433187670ed21ffc40d929f243a124c092889914b2138c97384db25b2227c0d68705114a4d5425b8419278622aa331c25107660ed41dc86630b82287428688ab02664c5c03b84c91199198e0e483b30772124c0868125028604c444e46218a1a132217dc88f0c42267c0e4825107660ee4249810d024a22ec90882fa8c430ed41dc81330262228a17dc725039213f41d983b5076e0ee4673929f130e1bcc97384db12964b640a581ad0e0a1a7c1c5896d0812102c25b843305d225ec4cd81330ce6487c0b8892684a30ecc1db948104a2267c447864311760bec01589270cc6215431046638e4a) (q (ReplayFast.packedGroup 6 0x4ae236cc09b0b76098a36bc1cd23ad036e06d802c8c3b111430e92fa8dab05448fb880b25b51b4e966912d222d069625c85c9034a4bea247c5832899006e00d848e8cdb006c33646d180361f42359c01b25d10b9600d82e4820f006c08346ad8036519a350c01b0d651a7e00d94848407006c101469180364802097c01b025d1a3e00d92b68573006c15c467d80361e8a0fbc01b03ed19de00d93508ce3006c8c6466380364c122fcc01b0bf1047600d811c8cbf006c99f41238036048a301c01b2371085600d82148bd7006c96845d9803649e22c8c01b2281154600d86ac826f006c09b413b803604ea2a6c01b223900b600d802c8a73006c2a845039b06027227fc4fd1d9a13f44358e9289fb1b242e2442183c607942108e0689ab00fc31293688737071c1cd44d1a602108611180188707137c2e1436d83622572149c1c50525045e08b89ea86b30d541ac42478e7a2d42021c043048d0cce39c88f086631cb43f44227844e1ff2197c03b107d08162b18204861b1ccc47543078e5a4c62182c36927d10be66bd817a84df024413742c18072479a14ac35319a10a4e38f8c128523153464f412d83c204b2147c367148d0a366c08d08850b18cc2c842098bc630da0ecc1c113bd06862c2876e824b04940c6408b811602f4045814b9b064d1208bc17b05560ab44ad408b822e4a0c0454117822e022c2f19329022f07640f481e7011647cc0bd81e5051a237444988f3029e071408b828f1f8a0ccc1498291034223640a591a311c106860bd8291052613f41c78201060e22f43968284822f13f444981c503d2079c04591f311ba053c0bd838f03c60824196832f11c20c9443988fd0e4a0c5c46c86750c06045c14a8828829713f40bd838f03d2079439692330f961f0c0d0814b104d0a360bd808b009e468c47082af11f21cc417c4285864623820ecc08b23460a140f481e7011647cc0bd84d111c235ec0ec4285850a022c0bd81e303ce0a34479895711620d3c13f8ffd0bb20abc4c4428d89a20a1427e81e903ce022c8f9817b071e079447088930412072c396814f1f7e402c7fe828d060a06843e5839e850b07a40f3808b23e6134446e41d984123ff2045c38303d2079c0ec84d11206022c14283550686056c449408b89a2240c0ec808b0a9a14ec2a4854328360c6446c832711fa1c840f181c710b20af630187c6851f05ec0f481e503ce402c819828b1fa1054e33a8131071e13fc0a981a1257e1edc147830c83b30e0c0ec408b8706022c0ecc4d111c1022e268817b057a0aac04583830a9a14ec2a485431206237414287211a560e743e587c303b2071ca0d42bd89a222f2142c2bd11c107660bd838f03d207940f38fc51ffa40cc100829305220cc446c93550342052e33888de81170e0c0bd81e903ce10841a2834306da1a7c37d814b0346056c0ec896311a624f44c288b90556070c100808b050a1354274851d13210a1640688110f6a1f3499a9177074649944bc89910e4e26649a384bd1339022e0ec88d306da24f4195817b04020e0c4b182ab03d2078c0f281e701163f120ecc1e903ce0d0c0ad81a302960d1437d836d06560e0c0bd81e303ca07641428503040214e445082ab0cbe022e7a78fbd1f8646c42d4808b05821e648988ed10f5a1e0417b85eb1f9d197e0bd82ab084222b428e88b109ce2084405924e8bd7001441f45398706079c0ec81e306aa238413e80bf11c1140e494835511350a164628355112107661c1817b050a140c10081d911790a160f481e70686056c1a2869f06da10840bd81e31252236449788c311360aac0e184ef0509140e0f281e31ea207a40f38fbf0686056c1a2869f08420cac1c185030a7207660f481e70686056c21088c5118e224439081c303b10a161ac8285252514e61c1832b084207a40f383450686056c0f28fbf0346052c37d817b0a72228445682ab0e420e743e387cb0f861ed43e0879f266a0a6445485eb10ba493a2f5c4e709d622c45e688a68a7307947ef81e903ce0d0c0d183450df6108427a84ef0a3a25f2281c17b1af62384476889309de070c1ac853918e600ec2b2919b236d0e0e1c184d1064622f4192859911f90e0e95c84d111f10db60f481e503ce0d141a1870527990a162de809f05090c16182831911b10c1e1998305060e46ba0bdd2e302f50dae0f481e71acd0afe15f897d116213b44b842bf857e22b427288a6857f13a4279896e857b0d4446e420991260d3c46e417b82f623520ecc1e303ce09fc13e85bd013e02820bdc17b0bb602fc691417b8cfa07640bd8383112d05ee0ec8209121a19f432f890f123e1cac0f481e30386053c1a7837f060204341cf87cb0eea05ea104c1e903ce0db48f941d9924a197c487836b112e0d540e1867d03d2078c76a87cb0eea0764180810d04122434210891909de25da104c65f121e0d540e1814f02f705ec04f8a0c83b324941b58897123e0d94486887703b2242418d83191242166446041d98cbe243c0e18ed50f861eec94d8da90d4e053c3e2883b0f961dd43e387b506aa1cac43681d9057a0afc09886630222140c0c086d522ce020c6b0914b0f3619dc3a682090619140e32f890f0e5613d4277891b1232333448985030bd64d5433a8c4d1241198e32f890f03863b5493587c686d724941b5890d0d4e197c48783510cfa) (ReplayFast.packedGroup 6 0x8400e85b68f3710c42178c228f2b10c453645b787721e4c0b444d98b6e0ffa1b6c4d906d9029e2d280a68f231a84270477b8aba1b244ac84fc83bb08c40ee8d451a6a350c6a482fd1a751d7636484fd18521942051c0f302ea00e4051875d02310bf62ae85a3075e133c31188250a621f843fb82fc8c530ff426e451381d2360c085865e89a70b6c16e82868717058c0af802c820f0574083433793563b5c71343359fc638a2198c40505fd0b1621a8330825b30fc94f410f821e10d4218947715c1043e57d842f28ee2b8a008c6a9038a144c40b8809109a0ebc0a884d310321dcc3dd881b0f6a0e2c3928c5118c60cdc19a8629010a0444087812d26da451c3fd80110f624c941624777a3c616c420643fb888a0fea3a4c56b00351c060f582330e01195e32384f70cad01be037806b03791c5e01c8175229909a691f826925990d8e35883630dd11c4e32d866c8e1f17dc9484709812e06f2380cf7b046a38ca375c70d0b0e51cc1e940718ac207ba02bc05700e1123e02b848e8b57015c2d544a980ae12a2372c0571499148602b85208c73015c31c408d80ae0232371c05728bd18c602b86308443015c110461380ae342a2f5c0570f21040e02b81028aa3015c2f5452380ae46ea285c057239d142602b8de88a0f015c2a840f980ae03e2282c0570e2d06f602b81bc823b073408e44fb822605b2260c05700e20f4a22fc05703ca1b6c36f85cd239e14e21eed2d3229d0f669bd8d7083572e0c29c405780ae315a0cbc56907b1050664a858c81471f6c3f983dc80af065c0ff80571bc61f7c02bc1970146141428485070282015c11e852b00ce36ac26490650926117c29f831b043d015e0cb81ff00ae0f8c0cb81ff00ae0f7c627414183fe05020cbc5050a1206ac27d819719b606ac05184c1090a1f8a260c1ab028208a42828509098213ee34c84c88983156c051846118ca36221ecc5b10dc609c42f2437380764da217ed461001a148a0ddc5651ab106de0f787870f0a20b441981b38c9e14b441741ab832e1e5427d81b3036e06ac0dd82fd1416317a17ec2fd141631b217ec0a308c22f2c3ec878b101e30d20ddc0a308c206ea0d5c19709f606cc0db87950146118466781ab037732fc697822918c906ae0d981b7035633d20dbc7090e0214142838ccf0eee101c37281b70376371430486c916f6308c60e80c309d22a320ddc4070e021c2437281ab036f14142858d391a8e181c3648cf88367352c66781b3141631fa0d9cdc90357183c05f80bd1701065e0cb823f037606ac075419785ea0bb417e82dd0982141428484c90e1206cc1a387010dd206ac179818f0e1e06dc18a83d909f61c4c28285070a161a344d486eb06e6184c3a48a6302ee29bc0cb4749814611846bb8d6b1aea155c30384fd18521d22375c70903660d1c3758d6b07ca3592375c7090e021ba4282850b14c605dc62a86eb1b2a10bc3668a708e9335dc9af8d4c832f1c2438086e90a0a298c0bb81970d9a316a375c7090e021ba42828d651b2a298c0bb86cd032f28945298a69045e065a260c70105e60bf405181b70e1e124434e8c711fe90dce0dd81ab080e03a217ec70103560bb41d340a38ef6028c3cd85050a12198426040a39982028c6468ce11b410326009946881471dec3d180a302820bd43a440a385fa03243bd80a30f360dcc384870103660b8417889af06461bac6b785e316611e8e9b0877a85fb028c1b985050a0e0bf23a4c1ff19f608bc61d42fd94362ba42748ae681471dec17e856f0146119c3a442fd9ae6028e384879b0e021e8c375877b195e028c6c3847105fa3292051c77b195e15bc05193631949028e3bd8caf19c6028a3d1c77b195e06ec0d585690f461eb46c38407078603923d6c77b195e1e8c2388ca5192e37323d1c77b1ae6101c50581bb035631e49b580e48ef71c04384879b0ef61b923cdc3730f461e6c5ec47a38a0a141c28087a309ca13ac54447a38a0e14142808a8309e229f23bdc3730a0a141c3d1877b0f721eb43e887e70a0213cc2eb8c168fcf1414283842f14f91f4627284eb09da2a242eb8a848f5b1eb427685050a0e142c53584f317e11ee63d1877b0a0a141c28587b909da13cc2188bf08f731e8c3bd837308621eb628285070a1629b42728a6a8ef71eb46dc8cab1b9211cc3bd47ad88ca37223d1c3730f362f642f18a3106e61e6c5ec85e30a0e1e8c2748b5a8f470dcc3cd8bd90a0a178c5ae479b86e61414283879b18fa29d23cdc5050a0e13d42778c008ef71dec654437386e60bc43cd437381920dca3bdccb508ca11bc652877b19350dce3cd82ed05b60dcc3d187e70d1a05ac6f08cdb1aba11cc2b2803f01e2189468b43738f360b6c17683730f4605ac6f08ca919b635742398565007e03c408c83d70eba088c0768329060630ca3d1c2ef0f351e8627884e516e11e6e0d993448f2b155c2ad8ce48ba749bc09881ff0f2a4cea2e5c5cb0ba614e23ccc5e328391e4e28381350cc21cbc35786e50e2e1de62e685dd0cf9195633286550a71194e1be86528edf4b346aa47538c4a157436585a50c9e211489880ed04951d462b1846f0d921d2c429474d8e4e4fda36ac4ef0da91cc60898a148de7022c1a6883d11c11b5e0ae86d680e301c468646f18e5248f20b3c1670d760d94a1d437b8e6a19ac1bd46ef86ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c4e080791fb10306060834d039a088c92180bd035e033c0c580e6853341942a841cba46e36643a7926082af04c47c340c18396022c0e681572486030432f41cba52a0d9c0e582991f0a13444b7942d198e490c05e81af01ce1e7c464807712e11e7e1cc82230556502458b8b0f03e62c2214cc9d116ea2c9493781ff040244ec58941cb83961e7c39b81cd1fe644f46bf811c8397072c15582990f3f27445928b7702621c8403c923085331f3c7c287c70ed250b49fe8cc7160d072e0e589d1164a01e44a941cb8e6e07340e587cf0f961f0c40f879f2542331c89e8299236a2d5a268c4d1023925ee1a98b2c92f328ec1aa8b7c92ef0d3c621496992da25cc03c896892cb25945b04973a1aa2dda4b8c10d1429048608d8121005925be393872116f925a68bb87c70ed22fd43968a1512d24c5a4b6c9d706aa268a4b5d345017a31624b4c13302ee28ca14ccb0f16962c8414c49679c9e0fac85d439d8e4e0e724b2cb4713aa28ec16a8b7c92c713243448a3492c300ec1ec46c7952e2a944d88a9d0d8e2a6a497c68f125d251e023906502512446118850a86970c3c488834a927f2fd44a389d102622c921d7c3af127d25665bb89d116ba0b5451b476f8ede089237acb43168e271c5a486f5167925262758b6c928f2fd41cd89d0842b0d1c12c82148fa3022c0c88193008e1a3a34fc69f09b9179e3e889490bce258453d894714e51f463e8850112b22522051c46701451a4e16483428cab1a4c32a418ba392062a289c8f50a2523a65e78ba517b610745c6412391d227ca072c0bd039a462c7f48c5901ca184c09149619b660c84602495d879a36624acc4f11505255e05e8c59119125565c68a41171623dc4ec495382620e6a4a5c0f9025125264a487d10a0229f24a4cc0b1802251e27384ef0fa229d2466c8cd0709251658289bf15ba2bbc3638af48c6318c433749439a82389a4a0ce2f07c6419a49ed40312a60f7c86848b391662f5a49dd225099124e6342858c926b26dc5688ae50e9a2b7a3c1c03f0f0524c6461832889cb13945414137826e0ca2429ccbb10a524be1c58384925b14cc29f866e925343c41ef83eb1ccd23661c282db11b1214e98781371185015e02b88530379249e16e8224924b268450b8a1f257a2862491cf69046a3892490ce2507c6411248fc3df2089207640e8ec2923b3da4632904286d70b3c2a641259b06175c46881cd023a0dac092404180823b0a48dc30b20b124662b092ce922f3d9c7b9830b1ef5245681e9089061641f2489cf7118ca415a487c0e11205243609893932649242e24c840a92131b64205490788f24642481c0df01f2153235cc34b0d6a1ae2091c0cd024523f616d82ef021523ee64484f509ce29fa3d7c11f00590c2e18587af26d923c689a886891df19f434e46558b561952476c1cd246e1bf437d873b11ea132c26480e91aa20334a27811d11b623aa442c4f5110923ae26589f7081523a64f189f113b210744f748df8ce20632097c0ab025d2376057813a91b31aec97e48d78bba173434148bb815e02f4016838502be22ea2a4c5490a76179246ac3f90fc92346468838491a70bb412048d185b60d2a466c6d70d7923260e6818c918f30f467e4877809e1d04282486590ca069ca05853d0441007600e8876918b015c1e848c385b60c52460c53f239522fe02a9126843f0a240bd839701a2073489d81bd00de087c09b80b511e920be285821e8acf159c417447188e23e6c2398f9e88e311c423a8fb891770b3c1a54877802621da45ccceb0d0a14e245bc9070bd522ce53c8c0906423042458ca57115f0f941f58e5a8d731ae429c48ad8206472a455c48f07a51a1e1b482e901cd1a0e34386830a7122a61f882a490fb173443e48a78dba1b8428248a58d2a1a6c28248a3826a5102450c1a9037203aa44fc6d908192276633810a813b153432f809c9127224c754489b95621322360c6c107ca0f6c8574899940e046244bc08b0cee0d22439c407080a51cc4394895859e042a448cf5f247521b6448886d1c9522464368890912742f48598f17014642e2436c3df07d6391a0cac19510da4292448c3e3215d223e3f28872911b31640fc488b8d6221ea441c0910b72097a440c56d19bd21f628385e490f7198443cc72f0dcd21de00f8690831f06bc0d3818e90e7445c67e4871812216ec8df934107fd21760349117136519b61cb85690cda21742f2486f88061f92436c3e91c8d218616b85388a0f19f4283485d8dbe18c242bc23d24b9214e25583d0909b0fac729483f83a603a2417c47118c920ae1989116905303f40164645a7ba1912413c6c90d9e414a412c06327a51a86884860920ed136635084d887270e4c167808d005920864e189c113924fe44e6481d9ede3ddc7b980a31d19200e21a8802816702cc207809b0501205e01c87630eb246ca408d39103d9203623c84c9101323d425b4803885e2ea23d1c7a3021d1ffe07881b08ffb1b3c366910c8fef15946ee47ed815e15323f4d36524f516fe61485be8fcf379c3f1d16f09f91f863648d248b4314b42d08441099a0ffa3efc13b09611ee630684fc876302bc01643ad875a0ec483147b1826a0e123d6d17f07fd1e8e0c28e0905560ac42178b8e8eaf0d542dbc79b17fa10d45fc41b180721d5c0004125824a0e12010c1b1003e) (ReplayFast.packedGroup 6 0x41608281bc863b1e5c957915880b7016c2bf843a85ff4c3c832807f0992148c951938302d105360a6904c856b0c7417f428f856a0a3a18ec2ab06aa0d3c5c242ff855628fc1a88a48856b2b041aa834f159d0a4e119828c851f2894a0a8a1684a30b3c1a1424785a20d120f9c1c303e5080657f89b915d22b5c16a8a1e83e71c8494641cba25210320dfc25510c20d1a0d0c13b0965025e04b826680eb04ec251807482e3040c2544147936a0c844d0412593fa280c4f0841d13cd048e138826d0601030628688e902461c7c9f78fd9173d00469388010814322e428240118182004439e81d3014208f418e921515920684948406f83fe08c40338ac900dd030600880c10c2e08f4073882b10e90306060934b154204949438aa6824b030454b89b1064228440e681cb15324af4217835106222a5402791450c3650f439b83288143074c39e8011242a07fc1189213228a142a02bc14713a1004694380a100220494060831706321c2c0ea945700ae185a092c0112601028694380a081ef0e3c098814f12de19d435381708143004489d80c101ce2b2430b9145013e36742de80f7037e074c0ea81cd11a20d240f98327080a0bfc270812516862ddc51b842116da25bc0504125828e08041c4896f024a2c645958a3d16ae2dc4098836e84032d245168b2d03ef0d4c14941f3954e2a5c5508a11152a1c8493340f78c2e44ec00880e71b3a22848a28e63159203ac04680cf01ee0904469832705ba0bd419181f705e60d240858407017a4d2c7af8967116212545984125a63a0c841288a2a81ef185c0608a91048e1cdc30d80578be6013c45080e7080e0cd2008d13b00ae06fc0d181d303aa073430b80110bae030418c870a8023185c2eb9145024a08fc193801116862dd43cf89d0802308fc03b814701ee17dc17f8d9924561b641e288d1112e07cc58e8b49168e28b45968b41110a19e41d98353002107ce31d81f306422cac59c834f0ba507ce5148a3d14560d442e94147938e275c19089a2824b030438540578c2e175c02b831b0632030455380c1154a451418b8a97024a4d2c5504125818222f41908a11017a04741478a9b03e62a5207bc0f702622c9458e943f165503de0a387690f8e03dc58e8b47261a2d0a07bc96f0d8610841cf40578c2e049420383310c8a185c092913b0e1e4d2c2eb80af01be490c3778331080a101c6ce9145047e030430292910c361c0c22983570bd61324230820100ae0a349c48fe52036433c2be82b480af02bc06f807d00f6236c02b84a3117600b4481866301de03dc9c490a721ba3c942ad817707ad03de7bf8fa91f4e3d8c07b8f8886af24f486d91031f56236c62e89031e71049689d86ef0e1e0d5c30b823f018223d407480cd25ba4f7409286ff009e16044c6893b096e33544d541258c2e44ec377823f00fa1c3c07492370bae033496e8d8311ea0d5c8a2807b00ee4a44a2b861b0e320e0c1dd8cc30802049404583490fa2197c4af811f08a62f4c9b58a3506ce0f1453187dd07d9114e3a785f70f590e0e89d86ef228a1c3c30b80e9019a4b7403e92370bae4a44a2b861b1b0623d41ab852111a2022c32f84531ebe0e0a3d6cb4316ea1e7e59284210ba51d3e4e4842f13a1114e49e8c950966114c2e145218c2e01f491b8d8311ea47ec1ab88ed127a236c64a852111bd1c3e89d83270ddf030454882470e6e185c377861b0396101c322c04f066d091e06083290c8a091c54c46efa28a03048fd8d83246e148c54c86450e6e186c03f88ab009e1b4e02589aa8c8b03044d88a9302620e3c55283290cea1bbc98492a7152a2a9c50886a70e3607040a78170884325cc5a143318662185a10ec06f0439030694384210182013c4a145f7885e2cec5ab8321145d10869a580c10bee088c92585f3084117c63d68538816b02ac05a802c8bcf3e2c9c490a888b33da49c4904287ff416c9c48f7486cf412480a90b31fb63e2486084591e2d087e11b82331c1d0306060861701ce101c67e82230182087c0738617080a1b4a10fc0c10446191470340c184460d5c10f80c1008a505c65d80690b19030611180c106ce515c1ab821f261e14f447a85e71976162c0258d99127a23ac9f083fe8bcf360c111836728ae185c8a28357043e4c3c815858d17a23f24264895d09460e0a2e5ce971ed23ff4041896084cb1bd47c28958843f088c30b914528ae0304987821f0842497465d921f0e8601141328d832875108611183670842185c81580c117a2132411282cd0b95087e111930f06ce515c948842106ae451430b80c1072a214c0258047008a23d46c188c324ba487c3a1821f04ca0ce417885cb0c8222dc2f38c4b1279179ea2b86051b3248ac24a80150bce4202268c96d138d0d9e18d80c085cb16745ba42019ee24e2482b40c184020304172804f252216745a342e58446080417292b90e1e0bb41b38e0709a22f422a8c59d13aa4fc45be418b96321c7c0c544d18c2e0d5c948858113564d2c203856b101a0f0a1b3c73d157d0b96111832884031cdc11182e501820c9430d85f5009e44ec5858b1d167608047e5934b14a90306943822307320ca49a5822301820b9639b9215157d030611183992276030439b8617228a186c2f885f3009e17d419b91ad080e15ac6a08d8300320f0c96f88d105ca25a45e4418b9626)) (q (ReplayFast.packedGroup 6 0xe4403b8d830a4601fc02582c38e7e013c16183c58526043a103c063062e074c984930707220f141b8940d233e1bec238808b26ae00446c188f50ca603a467b80cd27560d1c15d82e1059e197c0259181099611841038bf71fba244a103c59d0b2e081a238c063078a0dc48cf86fb260e074c0458d8301d203349d5834705c20b7c167865f009619121e2c06326120044a2181d30722360c47a852319ee312c369807e872b2e0c36841f794422c0c57d81f71595081e5108b0315f62aec10389ba859b180c15442c39fba4f92134c6b1275506d6147859b0df1018e0da82691922018c24d42ab8abe0aac15682b1072a2902155c2950a920aac27b8b9a84d306d416e832904d2181214cc4d7081509a624d84c90d124a220dac605065209a414c81b50bc20b0c1668c91019a186a166c5e104fa16c400a832926160b32161c3290a560b0c9b38c7b1922033435993aa85f715241aa8b9b05562c0a161c27d0bc600441e241b5853209a4194860500220b6c13882c3044a483408b85e10ba21a0c18a81b517f61322161c29906fe0d941be82f1069a09a400a83290c0a16f400880770a564c3c23881d526ce31ec146851d0b861c6416182fb0b36165c56d42fb85620abc2cb8ab285870bec1618be285f70bec4ed823315e64fdc4dd42fb84660bec575454994260aac52244718ba207943a084c909964f842e084470d7a107436843958abe0ab427b8b8c867b284c1568a40852b27d45328be51772070408984f705290bee17d839f038e070c4d642fb8f8e1f143b4883b05f6284c581865716010bee11982ab08e205144ee42f98bd63e1214cc26906520e5400888051ff6013c17c806706261d0c0688217246a19b46488549009e0bbc4538cdf10ee14dc19e4269865209a414c82fb261e178430dc08b1b0623d45d085cb2756180c1c345cb85920d1c3828a5a85f70a64134832900224c3c30d8135070e4b7418285cb23920bdc16f92890dfa0bea2e5c5cb032618c68f08597266d186e832930f053209a404583290c0a004431881370c36011c16f865f044a32442644137a0ca4c3c1948fc9009604dc32f8c9112c518c604585b119be4b7c64e8569059218c230dc29904d20ca400885cb2886022c1ca88f503f22e8430d946f0815186e18082c923c2167414742998c36178c134861b04fa1814295832900224c3c1e2936718f60a64359c1670b850f1603391c925ae1d0426484cb078a4b34676461b86520c3c0338269072a186c8e492d71112117a30dc32900ce09a4008944324ba1d0c2f285690a93472496b4269865209a42a485e10ba2006434188f51185152616d832904d208943028549250613222a4c329044a00442a484c71276047437e88f514b60e12134c2ef05e20ca41ca8605062614ac314861b04e209a44d5461b8a560ca418983950022510c92e874301a2179464885370e821acc30d80d1192214ac1949203261e4f842e146b380ce0f5455884ca87b33a647798f6b00720f62354cfc704523daa153d35900ce4d5c06882a68c0b521c30246318602011c6d581370d65021604283d88c0b0ca430286a901161adc2b482f505c209f42d8868325124c4435486b705ea1a8c35a43c58ad2022c1ca936f078a18c235bc6a90116181419485d10bc21a0c35b82dd2512126a35bc6a90c0a174419485e10d6a00541664147a41e051c4df4275851e09d449a42cd81161a0c9879065059a011c16f928900590b36045868325ae0c0416482cd275614e42ff858c8d6b3a7c8268f751ae21e243ac800102f24202359c6910e1a0c52354c605065209dc17882db05de17442f086a90096006434188528d530ca4181863d0d47005449e463da30218f2302c329072a0044815860501161a8c17086a911ae1b7c36d866b0cb2141422f804f044a2f4436346a98ad20ca41ca87411af217944f285ab0e160c4c5e846a3a0561814045832900221a8c46b86a925ae064c4028bd109c62842351c60520560ca400887410d461c143868313100a2f444c683f1287a1c2a351d02b06520e5400885ab0bca15ac35186a9808e0b7c95846a3a5ae2014322cf7520b6385c9c44605a0560ca4181801105e20b6c17786630626191409a86048cc720145e88f75210a40ec3c18efa8c8b1d041ca83030b5617942a985370ad618f402788771ff60cf491a463d9eea421481d8efb20b6385c01f886722d518ee5e4891c8c5304d4453461ba6de141419ec33d119918161ca8369114e0c4c4028bd107e226322f9c2f1050d17b61b883288bd7143447d45e9a5c61d2227dc1c109f5117e2ee845e8a07033428145d78e3617a200dd2e3003504560e381148407022c1014595853621922c8c01111450e36393838c8b0318f435942b986fa0ae2290d2e30b21091e35a82468a1707148bc43fb8d6e0fea229c26d110105960b2862886c71cd41b1443b8e4a37c220ec1ff1221054e3548152876b07041da41158bda04521f6c2b10d450f5e83891c71a0e40221e2d2d70536085c38943b392f22d1a1c7c2d7068d06fe0af81be870715143bb436fa0be40d47b584d51de505a6a0b906502d2148a1b3c5950d790d5e016865f0a050cd6140833504cd0ce60738281261e099a19ac28106720a1a14cd30f197601249d541f9839a360c07381f9261e0a62198c71b251506fe04581bf0691) (ReplayFast.packedGroup 6 0xd742f6825e83333d5c0abc3a5154504f69838329027a012c092413da0ca4c3c97186910e1a214a092c0630825031e181863c8183118c8884067958e2b0c0638aaa80c7019c00a806301821a642b48667078624f2091c4f5134d03060338015261e00641038063018215ac02583c31976360c2e8812305de0bcc24385470355048e00c90650182012c32f8067002a15ac200842700c60f0c23082070bc60ccc3298d8319760c94008812304ee0b74136920d068638240da812519aa13744498185086a0be2092c5470f4642ea091c01920ca0304025865f00ce00542b58401084e018c19283c30666081c32988f50a9e11842f185d11b0632ec18d930f0d1a16f40088077024606ac38384e1027a38240ab8a1303320c840928af5160604cc9ca41579c123d540ab859b05f6061209ec27d049a0b3430f813d051e07dc4929253091904f67aa813d030a0ac437c85ad06e63e42091c01920ca0304025865f00ce00542b58401084e23d403183c30a9e081c2f183330ca6360c65d8325063616f40088077069a09c41b2920d1c12048c66a84dd02ae07dc0cc8435028d055e7aa83ed05f20612091c5470f462f4a060c20701824c3c00c8dab00c6019c00a812307b1051e7f98ab915fe055c4dc412385e60bbc13e85b105be048c13385e11b0608340d54123870e1c3438385470bfe11f432086d08183081c09182dd05b609f42d8930f0182018c192831b00ce005400c801100ee09a413393570bc2178c168833f187206ac2a385f90d820a4c5098147097a066417d8355055e2ad20a3ca131c12135c183814684d30b7416d827d06360054832824d05b24e1429f867b23a60e1c2a38c7b1012130a091c2070246018c033801106360a9c906801920ca01dc2de8207002a03042f182690092197c6488063064a0c6c03382070022360c14a426986020df4192893d0d364894284419995aa2b644da8ad103322ada060c20707fe0b7416d827d0b624c3c9d9846100c60c9418d8067002a419400c868d002201dc6c188f50ca6153c14686c1127a1df434d84bf0aca13541348293051e07bc2f0824d17061e1c0d58e09142620b42fc86510642061406044d5a6de4d5c936863887ff018c1928067002a081c1ff827704da178c4f280111b061b041a181b487ff018c192831b00ce005410385bd00220c04138837d06ca0dfc153920d07fd120e7f980c087ff1184346828d0efa0ccc14993891c1207dc21a8f2d09aa42421ecc653128d0d0603489aa867b128c4d542b5856a3a647ff808307b1019e03180670d320bd417886b480cf419400c82070022019c024856d04ee0bcc16e849b0cbe01a44d583c30ca632442008461084e138c1eb8e9d1dee1ffc81b4067867a019c2b583c2807b18ec01e86a91ed63a645028ef280cf018c1038019261e019c19e834104d24604192868d0ca6251c1ff94110c7611665698aef06aa286a1ffd1810d522f24a08803c86830bbc138848328220ad219ec06720ca4c3c00c820700c6004419e827d0b620d042b58fc90096197c6c186530802324494281ab0a8e121c27183d71d3a3f747b883dd8ab61d521ebca6f0f2a2a120d5c3870a8206ac9d5403da7123a347bd803d077e1f643ea875b105a00049af81731ece0b7c761434180c6081c00c930f00ce0cf41a0826984fa16c49d985df0e5e04d4477838704d222921a0c019040e194c6c1833d08c211648c0827d261e4ecc0338063064a1a341eb869b07ba0a3c4898b830da226ac1f28dd9091e0d041b743dd9fba0f9435443d788c20ffa19ec46100ce018c8328019040e1a342de82db05de09c41be836506fe0ad41b7856b0096100432f8c910d1a0ad41b78fc91eda0b94008833d19aa0f740fb859303de1e043c387db105a0f5c9af864d0c4640e21eec2291ed90cf65e8898c856b4e247468f7b1eba3b0c01e83dd26fd019e031831b20ca081c0338cbb224236ac8e99357054e126c025853f0b0a49b413882d906021a643e44117a5c6045a155cbdd150a282416a8c22852b16f403b81e304ee0b74136865306860a9c2f1920d1c12135c183829514260a3c15542959c120c1c26b82950df20ad4156833d241e2762284c4d71c120c1c1a68365052a284c155c4f3241e3e144da429589ae382418382ab1f0a2554156829489af157c184447183ce04249c2825300590b967688fcf09aa3f0a103c06305ca081a1b0c55907ca244a103c063189a018c18d8d8323f64194987801920560044238872f026a081c1c392dd151618e41b0856b1f92150443e43618cc247ec1b086950c5214221b0cd2706c226aa238c063064a360c8fd801920560044a2184d708e215ac1e18591286e337c08e88a511a21ad226bc6970ca911c6008944309ae11c2284c9ab1bb20c0226bc063064a00444d580691bb2312c9cb83d5248e45a425d877f0b360c22241ce991ed63ffc354898088e3018c008944311ea419400c85470f9201a41b08c4b07aa01fca3983f50966011c2d7848308ba0e5629b85e485cb013c008831b064a3fec1c391d32886081e39785090d6214ac20591bf054d018e031820703a60e446c185230935081e0318317040e00542388063260e4d5c1b8919f0dfa1bfc2c6808b03a6360c07480cd072a4eaa0c5c2e5031615441568b2688e3081c0088063002a4c1c18b935703a6))) (q (q (ReplayFast.packedGroup 6 0x41ec81b90030ea641e20fdc0bf003107e60bd88bd055a23e2082d29d13a50406080810481331024215809882e30db40b841ab95d610d45744159809e48d47fd414793f227ec2178a08803b013c00e8ffa824b07341af4117992a4e3c2fe9472818f4604063407f8dee4a4a033c72f0dd1018e85e8ebb02e63cea02cca5f134e29dc08a8a4280933b040b98f44807b17f4a3b402f8a7a14d41c1401980c6004403b806706360c9400c8015022e00bc34a869b0d320494025852b261e419403f865f00ca045c8fd8d831922184c024804f026a134c05885b5081e051c8c882870f3a0d34300815900b23f7401e405987ae061402c84f309ee1e6c5fc41598efe0c247aa82b1139d051e38384790782137c32085f9093101667c2820105620aac3bf4049a3f651dc1c38ffb09a602c4024813d081d00be03383250032018c01782f505e20b84143804f028e004400a81aa805f0064033832500c60044017804705de0bcc143804f00b100be00c8067064a018c008802f08c204940258547261e41948c883c31976160429a879d1ff50126282838702b100be0088067064a006408b8063005e012417682dd03f2151c0a6887b20ca464432f89e51922004498790650d2200546c194770f460d1c85d83a50df107e635180188317157c97b402f8022019c1928019022e005418d806300ee00bc0258547028e0a1c1408a5106ca0d34987906500fe32ec32f869100ca44a4a288c91085a38245e8810f0905051e008804b00b33fec00e807e805f006400a80670d1a018c324802f00b23e640a3803b007e39fa0a3cfed22ad01669c4894e805f32cc9c490e88033006401781fb00b211841e1820680b3019c01782f305da0bd400c806309a61a3402c849b00d2051c2aa83df0c0e488c3ae906a812f056c04b4147a0923a7477b907b206e05cc2aa814680b33a8c8288eff02e601620a3c81703150166751908b1dfe40fc40b8557031500f62308201028e24944da88f715b900be008806300ce0c9400c828114a24d2414382f105de00f434684d3005e012c03f80591a46419432f852b1f920d941a6807719223db448c820d08c20f0c29a833905124b940fc8e9d1fba3f2c2be803b1a3907e60fc8269030a0f5c155860b0e6227e2106c91905ca08a42bf81ef0f02103c3c68f81225107e60c291fd07ad00be32489ab20ca01a403f802f018e11848b4939709462302063c36f27120efc7bd939f1ecd00f600c8063050e0bc4033868d04ea095200cc067064a0c6c031803d041a09dc34c801920ca012c32f91ad1f92004403b91fb03f232440638487128d031e180828f00ae0a542108307018e10d48fa8f8e818f031c6e08a38852b247c824428f8d5621ea13bc03d04eb3f24420425fa6260e6c58e8b4509422cea106c01100c6019c18d8325261e00f47e491ad009601fc65d801920ca197c17882ef00ee0d34420869500ca360c8fd8c910c26083420782750786130c12f8537254611743c983f500ae09dc141cef708e641ea13bc3d7030a17dc4a982d5176509d60328613064a189c13a86d904ee1c1c09a88d084ef22942a0947709b109d600e9281241a4b9412d85ff0be109a61ef906884bf2d7459e91f516bd09568c082db05de385c1b793891d1a3de47bd8f67273e1e9a01ec03d040f0d0424d403d840e019c18d868d00c62cfc34c803d1bb226aa01ec64913564484a08803c841b031c49f8b1d138e4a3c5a1420785de0b6c17882ed00ce0c6c34689ab224250441b782071fba0d82103c3e506dd062e425935e829b1c1437d869c826f2d749fa8b6280cf018c033808b20ca081c0c58287009208340e582872322279424d806501164194024865f19760bd40fd828309a600540088077065204dc49393ff26722e8437e87050e1a1a0c8f186e704aa10b41d282750df20532106c06300ce062c143808b20ca01240e5820c827b04f4894420d80c6019c0c58287093601940248cbb03f60a0c269832926722e848f184108317081c0338011041a097c02580490315097e832808b002232ec32f883f100908368d48ffb01a232420c5c207009e0054008806700ee083418b930723460f140c5420d840e0054008806700c60ca4402830f0355081e8328067011604947e4804b00fe197c0328c91040e20fc194420792c621020fbcf391d7205cc85d41ab809e3fec97f840d035648d20e5c65f107d06d638687070c8217e20d5d1bf027b523424c40c7968a2fd45b940678032019c0d581b5003241940d5804b0cbe031c09e8011107e3fea0d5c13d05da018c0d5836503960a020d5c0c7002a04f4176801100ee3fec18b93570355062e0c593e483570b0c7fd4067818e0054832930f0032004409e82db05da0d34031807703ee012c65d865f03560dc42f6837d06ca0dfc140876f225249dc1218c91085a38244af8f57060e019c5098935085e4a843de8adc835706ac0fbc6a3018d06d61b88136818f006483281b50096197c063883f003204da0dad30f027a0bc417680630aea06d4140879d0a8a14f43bb41b5818e04f417782f105da018c44f82b508c245a419e84c6818f04f41768063018e0d94140912921063dd474f82b320dd031e06381ab80960064832865f19760bbc16d82f105da004441f83290606198a063d30f027a0bbc16d82f105da385c15a80c70652) (ReplayFast.packedGroup 6 0x23d414c847109921d0417e84b6853307540fb8c91019a0d8c32f41f7813e037c2ec8089020106662cb8bb5141e174c5f2413d9a0a104411e823f003a011c177808b015a194c0fb84c7025224e41c140c192720d7a056c93d003b341400e80bf0846102a010c0ad121d0076682801d00d2178c0108699018204f425c892d14960f4a09ecd050d32030425584a3003208f41c3807d00d2126c2658489017e360c20582f105c2022c13e810b085a04f2042c4350bd5016675d8fad130240b2010cd05003a006411e838700fa088c034849b0bc616f419383190646030424b84a3095602fc14c9367192212e46c18c4b11b60314066865f057215dc07788fd04fa4eac19582cf027a5234010918100b202144718916810b460402c83e5010901667b5903520b2185474c4021854e2e5401082bf07ca06647cb830b1ef9008602c802106aa2f5c16cc59717a90a9e04282a7057f0f947cf90d71d6a0ad62ad9498854f0f940cc8f7d0a2a183c2ab87a9054e1d1c323859e8333156c0f7878101da14547529499211d021604290e11f6244048508559077a1492042c557010a3e5486c90910c2a3aba042c199077a11a487a80851d6d0a9e5f28a0f151a30745da838905690a666828019064e030425180690936132c24981f7817e0064177811f011609f4926854c818313245258c948143415c014c8e31ee1007600e85831a0a3b5c300885700320c9c1ec8b3e8043429c4718f88803b341400c807d0bc601a400e8569005202fc2e8823d0446126c19382f105ee022c13e80a108c2196c29c858700424bec19f890a8043022c0348c950bce10b407780c107ca3e64758802107b9030679c8eb903ee06c2050c66f125a4e3431784b307a900766828019047a0e1c03e80690936178c19383190646030424a9487017e47ec6c180290ba217843a08b3f003a079c0bd808b11b60df4a398ff907ea0afa00ec0bf003a0ce405086e305b20a641b3401d80d2045c64a83f5085a0a9c44a801c8183006403e80bf06460c9c034849b05be0bbc045827d0ca6030492681268183360c4e28d9b27560d1c37d85190182115645985970efd10b601680d711a910461938018881b160c9c743ff8ab627a21f6c0d70d5a109a1ecc0151dae4b940b743c599ee2312036c06d18790af623788e281bb456c1f282bc80db480c03640d9a2da036406e83d0876b3c941f48dfe80db01b488b853326a50ec60bb81791d010e9e38087ab1c290e6e110824085670acc6124395960a2bf427a8a22872308dc1198e10870711543684373a0b2417c232905c86df079c109829d0a0d0db6238830086c70b3c9d5436186c24b32151cf1107d237ea036d203222e148403682a286c30c6461e435f888e1b421aece0d1ee208d471543419eee08d4717433385c20cca15ec3eb1cc1036e15e83a281af035c06d433f879a24e219cc2fd09650cce1a283430df6169a17dc17907b9021e37c8597010d030636280c108de0bea060c0c121d50bfe37e82fe86132a242758a7c85ff1c1438680a085fb1c14386871101410bee23290e285f3123c29c42e586aa48b216cd3850d7618fa164c4f317e9025604a8708858717148b780708557169415542b582620ed2159c4ef18310aae2b08dd122ad0a9e371845683e315843f181f0852b11943bd40879746021a149c59b16f10a3e39d917084ef4ec454a427581720ec2134c8af2331097e07c942e824f049c3d7425581a2502a112d26507460c7c61041fd8a0213c42724087810e2eec1a98be683f715141ca401d803a0f520f9c35503e5076e11481ee80570dfc01541999f5211a47d8417188662aa2087c1010601031e5b18b3d06aa28c2010c0211d6605dc73f40879746299a010c17902e63ca200ed1ab091d0066008808700420e4400e8018810f008400c941700d234c2010c019018e152c0108087064a043a0b4cb73013310bc5a940218032021c070947d064a006405f802080cb00fc3f04021810e006407094170a46031c13a86950d364dac0348f6d03b6101c03280df0022011465d8403084e0264261846108f20084839907b20f241b483b857d05f90086008801901be505c03480c7008a32ec07080650a46021c13a936b017a100c21381472446101c134869b0d2a0264261831b004205a4413879b16ad05a60088077069a097a04cc4bb096e0f0c0b885371946026406a410f8032004400ed417017e0072063c019017e021c19280c6813312ec9ba4087844a021c39f8019017e02648d68019080e00440228cbb03323f3204cc01901c2505c0328069261e132c23c8a350dfa1c141d3920706ba100c26d8168810f089439f81fb00320044a0b806904aa013c49e84c928ee0894070807704ee021c37e8689074e0bb41498fee810f0064a0b801100d20114027893d09961324070852300ca037c17f84b7197a10e423d8363010e0a4c8ee81fd0a6a0262043caa3154e28440878aa1010e2a7a13bc0bd0031095600c8341282d089600c80bf261e00640228255018e038400894171976019405e8403044a147437d86fd25060ca452d816909b611e47f58964844b132400c941700d203840228cbb261e0ca49f08225059205a212ac0110032505c00e80691081031e00c941700d2004400e89aa80830dbc0639389008108360088804840f181c8434201a092)) (q (ReplayFast.packedGroup 6 0xc8c0c2832717ee0c6451a93330992126c2528461092e135448a41e392ae039c12083611cc60d341918327009e12b494181e319fa399443991eb146912b61208361009e51dc00883230a4615840ff834d064e0c641ff84338022078c0c2851517ee3e1427a926f08650ffe56481d5244a03ac37d83ff11a107ee02d830101ce09bc12085b3159203446828323002212b42a381fb11a215ac202829d111d12b602d830101ce090410882131cc62b249718d0506460c9c18c80af017200b447e84ad06d247ac97082410422084c1e9824104224b8c07380b9015e00b48c18e63112243b2256c0e704de460c2d98ac9002223443a0829d0a0a1b8c34584ad094a43b22afc025059e32722a3c369026a0ba491a40db8912322c0e3872701b62c8a283c4891916165c5b442a389120a8c6458a3302a22d92244c59716890a8e1ce81c719161f2c5888ce9169909be383826f246908e698a8b448403015c1d98421278a28a49ce8b1c83c700442ac85151fe64e2a065c609056d016e0f1823901ce016c13c856d06320c9c19182ed05ba1644100811d080e0e1c56485b9013e0044202947302a6389c00885610196075499e9443098233f20a9d2f528861e42065c52303820a8c8f093370e4614bc5858b1d165a2cec5a080cb02a50a8e6b4860f16f22dcc2bc8b6e8403039c02d82ed04f20b7411c856d0b220c8c05e8407070e2b242dc8d9d1c4e00442af85610a46044c15193370a5e183c76c8b0a80b7039c11c81e305da0c64193832303ea0b7456485071106016c230857b1872151c10083eb0911151e2b0804f159216e444180110806148ca3986ed01ee186405481770a8d03de0e08b15168a2c9c5bc8b3516f603dc5a9457b9c4e047456485b90022148c3768c87266e14bc2ba405b81ce0bb40fa82dd1592141c441919100b5141e0fa823901a20e1c06a870723a9016e16e81f506460bb40738239017a2b241a18e27241a00442af85610a46016c08980a9266d016e151850708ea3f848668e5500b6405a2a3d2eb0c1e151c81645238a4628b22afc0110abd129e25388ac8aeb25ec5a4456180224c6a297c2af144e0d3c58445278a5e149c2e3455f809e2cf45af8387055e2c3a256c4ad0b0e18dc3454559802215464e98b73244e2d121cdcac907350926a0582490dc9152e30c94228a930d94129827c8a8f442402d8ff08a8334f400e452b96be10c45a54525a78250e20acc01102b1148e9cc8a3889ef13dc27984f1147914869958b5e80e70794039802c89ef2ddc27b8a3688672eac2198bb48a332cec517834f165d14569d18b728a130a9c25b4489891238c2283c5072159091e89b82468a0f39147eb805b202113e61f58e5e89cb0ae466f429398de3fac14944d9803a0a0226bc5630e9513565d98a4f09de2eba10fc21f1c3d134e2ad85570aaa3eea255c9190aaa3de2250c49b176210c45d3449b839e0b142178bf2848f091c29c448f82ea13e21afd31f06bd123655384f51541122670c8e251c661d4c711448396e62de44e9930d164d11f60128449034111765a28b2708af174c4e94451963a271c5a385d7169111363238b2a85f316ac17c443988de118c83f424d9d3a41b477b824d20ed0a962ed801c837f00940df8266845b41f4234908884570a9485d405b8456016a0dbc6cb036d0026116800883b7156c0ed442d8e661ba2166d2e305990cfe2fe833e824b02ec09243ff835e165214fc5b5053d0f5618c8018877b07a441443b18022256a1c9c01113310e2600888b4870700444ba4367802224da1b1c011110d0d2e00888f886930044465407586960862009c01300e9027603e809c80b7182402d4215842a0d22184c1e9072506de2ae81b683fb15ec0fe830886bf2ddc5b684ef146d060e0c18a87151e139c540430b818650ba17ed43528810afe15488a9035e4732159c03b102107eea2181fb0035060e15984f509d2307a031c18300c5080e0e88202857316c47c99298853f0a7ca0542a78dfa0bf2152cf3921fa03cc7d583ff1d710a661f58e5485071f9421385fd07a9028e74b8ef1208e413c051904a84f70a0c83b424d814641ca0fbd07b0d9a41da0ccc4390da9061e0c38039007e3a420c3cec900763a020c1c3b1091904f622488fc81833d14889846d221d02b6715803d87c64182010d07b20ee1194839401d9a0a006405f802105e2022c17082f71a0a10442b4823f003a178c13e85b11b0623d4926854d02164e34319844d0a7200f42e14087830e060c29140219a0a007420880ad018200841388d05047a4832010c0ad0dfe3414208801d0042030c4f29259099624f2010c0ad0e2a341411f8087011601ec070802103ee0c02043c0ad06463414208823f003a178c060827d049a021c36040c182de26aa056c13d06460c646828411047a08fc111801d0bc602b41a6827b04e20a9449e9477081606642308493018205ec4d5828d132a156c0f787890ec61d6414c82a7055e10c44a642a7926e256c2e9888685330a3447180591e5a0b0475740c19b0651dc2e885e10182132449d8c910dfa03342c685f0833323d4a3b84cb098e489464889390dfa033425b85c308a21b444d5877d132a0664495887f0ba625420ccc647033102b605f80ad027a341411f8301011617442f083230632104411e801d0bc609f403e838700f6) (q (ReplayFast.packedGroup 6 0xd0c063854b01ee274a08dc487017a07341e1853b008e046c32f80e887171e844a48b76861b034407142ff81b24bfa14fc425053e109a171c03b26f6379a15bc38b2385080e0ea830c83b724f4625826883770bfc25740878ade12140284071810e3d840388e1d047e01c400c8e1c820f181c2e24087820e021c7e08189847a0062043c107010e40641f2901e820f01c470e4087810e40a49b59022810f40040ff810703d6062474a8407010e40920c4d01f101e1e041ef87f32046407415b81171dce125c251902108da33ba083cfc12002076c3c28833020e3a54203901f204e1ee48124107803201ec025900103d6027c13e804f2026022c008901f1b060d5ca39860f16a60c9c1918251085e408c28a80c7056e080a043c1bb0096346c230847308ca3b9c8119021078603fc26f80190a76021c0c48107013906ee8138f61203e1b243dc8839106a1e2c416884903763b9c171900c856f015424391250a66407c1ef83eb203a38746ec8c4b28e6480c800841102dd01c61f5901e801313547c184d11faa08a485083eb1c861234851807121420fac72184d51f06134424690a32082183c7ea82290f021e14898878d0f4a20cc00482b71b6a403c14490970db2026c2dd80bf0f39137e02392a489a31344721801909a208f472144d5896e390c268c3eb214112de11f8018891b12342038ea70802425c00c8223047e0ad47c1448da1420f94849421d847e09220e9c04f0032039c202840703a63674068888f070d074e00c80e723ba2284564944302b2074c703848c83a7013c0ac923503a60872253c0bd023d123600c804f017a1014203830728e61cfc246915f21ba0fa473543538d4e0d4c2e744398c0649da1b9c4a7037908b61b98439045906462718306831b063417781908093064c0248306895b1bb497c9454894b1894078889889130ac41d1446382664f62228c4b9290d0c1e18384510b2e28ea228c01114720c9c2cd8a10860f004451c4057864608f403b831912be00440278057070e07ec183921d10361da498b8131160e2c741578b26823f006407340e3803203aa011c73f0032008c22881d3064a132c177811f0116197c07540238a3e038c0868317002226c45518a93154204c401140e385de118c05f808b0032074c07180cd019e049a231c45108c60bbc2448cc323222f1a244c01904d1118e9848463021a00444d88aa315362a9c55084f1086a4fec9f1446385de46a2011c43500451146026804701cd0a8e05f82a2889b09c466f42018402130a219c42f29350ffe340828286cf24cc21a8366877b14842b081130a450ece00588e300b90e6e03e865f0a9a0244648415588c605520d2c445034a172438287ea846b388c11a8f6685233b0c11a8df684cb322c5794249864e016a100c0d1070e0a4416641718e4a099206dd337166605c428c40c9886a2cca063c0110c61016e073805b018e0bcc2038405017a090406d80c90632231c1209183042644b499983d321d9036e1798407015e0134120811f00e633f2063c0e70646092402d82f305be0bbc18c810d04020c6412081ff018e4ccc13440c7817e02f44af80110776042406d8057018e08e421083b309ee1ca4486844d08ed080612081ff01162b2405e80af017e013408f86ed024e01cc10885b9040238b42438e288493016c02680af03aa03ac06783bd1cc62b248c19263250602f405f810d06320bbc179839b011609241a18533024e0ffc9b18e2687ff004429185610a42070407b84510a5e152a024c3ff264201221ffcf1b1d5605d486242a381a64b9406042658e522de2103c91711c640d448d905e83f72d0c9c08b7283c72384157834a829b1bec9124137811632dc0a6877910f1042620386ec81830244964406f8c1e081a02dc0e700b6078c16d92830dda101c0fd826880b7078c16d805b017a223202dc0e700b60c8c0f1806f290e04dc6828265018e02e4057810909ee0302132c0b9015e1244084c10921da01cc120413783c60b6c037896681b7099437a84f7026d01be0f1805b00de039c05c80af048207fc68282db06460c9c18c933305460d843b88ac901ce004406d80ad124238a4210840308f210d44a084dd0bd5036e008804f0ac2148ca3b84331252036c11c42a3848207fc73181e90022084401682cf25c2445c448870d246a157c10080ad1242061421091f5266d0806008886d12524cdc06dc60d040101be07380b9013e016c1208e63159234140f182db03d20c8c1938319002207548c1839b01d601bc67b83610b12510c32f8309021212dc91286fb09be0ffc06d82a287ff00442b0852301ee18642cb83b281b7004426880db07650f1e2b5801c83f707ec67e439da63e1452151c39d094a00442448431054612e41ff439d96ae2cec5178359169d0a8e00882a3073a27241e389cc89132de42188b54873b0044244839d0f8e200415189c324ea2732151d3130545129600888210a0e2dac5aa8b1727f22ca21ffc01116be2d1459389d316f619d40e3864714b907ee193889b2665078e0fd805b04820d8473180e71a0a0c0419381e31c52101c1ff91eb250628d471643ff84820d84073830103c638a4056895703fe398c1a6832306320e141ff832b06460c9c18c801108064a149208bf7030a051c937839d0f96207c2529081010a1352252c01107ae) (ReplayFast.packedGroup 6 0x44b404c824c81b303dc0c492e4816f337c2b580b705d20cea05bccdf0ad6510c2298085028e079c12c832b1c4e26ac00c854d01b24e5c1118497059e081a042cd9d02c2021466f86d90ad6102a051c0191a0902166ce80e7082236741e3801d0802079c0738cd50786021437d8707127651cc0b24085878e00746ce81610b62039c1e1846119aa025c13880fb0802114c0a3811f016e079c073807b0d3e088c8fd8301064605a41338081004a0e6c0a987410a0a05bc271824d014620741598a63010a3a820b4c1e704a60daa0b0c5e302d205842ee9283099216c4131930f2532367404b81e7047a0da415c82df05a214e419f80f700b905a694c81470d620da403341619b3a039a0a9c2a70cfa132204bccc70b62025c6ce934304e2106494c41478ad2054c1e484530b62337c0a3801900f6065c0f3801d08024d849b592c518ce11848fd88f5290e058408b86eb0965058694281bb045208aa0a9c5690b62079c0a986590a71054e2f185690a7e1b7c36d841d027a065c17084e4828f04ec0cb856919be4df432c82e1026a117c15f82b8827b0344166413b84e6039a084c5f928e503de0598011018f4eb40b4409980320c8c20880b3003208f4063807b00ae08a403b8098818f00440278387086607ea04cc011028e2fdc18f818513562cfc50a83d30946132c08692452885015e02b83c30a76012c114810f002208a4063867f01660262063c057078614cc62582290822095a04ccbf70b2e026428a4057882202cc6bf83d500320c8c00c823d00f608a402b80110096043c12b8d0f070e0f4c2bb853d028e04741eb81c117ee08fc23080b3030a0c7c09d8127005a098c224847d26d6031c07080df0806058407b834d073e174c3e5881f094103de2038403030a0c040848309020216dc07b81dd06aa1862063c011030a2fdc0a38d8311fa09440c880c703f6174c401413b80222fdc18f8185003208f403d822900ae012c08782571a1e0e1c0a3811d07ae07041e080b3015e360c8fd813b04ba0d542db9433027a10043db87b302a6207c3e1849b03f60e8a12ec011045202cc02b8019047e047403d804b021e095c1e98d0f047a0e1c05791fb02762fdc18f8185028e0f5c0e0839f0f8e1ed409e94430a9609162e98b26827b004405780b3028e50cc200850305720aec16f93cb09c6200c0fd413b97ee0c7c0c2814707ae07041a6839f0f96207c09e88a7081e0ff409d413d97ee0c7c0c2814707ae07041a6839f0f96207c6c88cbd0277126c28a410f91ba23d202bc0110782012c0598229028e1a2433f868517ee09140c2801900f608fc02b834d05b6043c08e82a7056a364449786b904ba00b409d813c821f174c1b34057803208fc114868500f6004433f8c4b0e220f0402580b30116047415383d7056a0bac02b80e101be02bc01682bd021d015e00c807b01160bac1fd811d0022138c1ce805685d7121c240812705d612c215ec04b090a319c3ef41cb8fda072a15ac7050dfa17345ef4257946a12d2059c411003208f411f82b500fa02fc47a822904ae132c1e18cc30a6614d462584b50e1a0e1c059879c84af01dc114801900fa0f5415a823f075601ec00880bf07820ecc19182090e8205946338445090211c424c8301089a103a0b2c3c1003201ec05f88f5057a121c0b2853f0a8a312c28441658032082411e823f017e23d46c191fb07b615340b285490166095c35e82a705f214221edc02511fa042c16793ab08720e1a1d9c0bf11ea360c13e8281080204f41ab43ab802202fc47a81470a76022c1b388db224a0d34098854f17ee4cec1b88184857b12cc258858707a50ad605f82a5082508a60088077028e08a412282b508222fda15ac185038e08c2122c323003108c61ef83aa84532fac21a8bec844f0f946fe41af87ca3c420aad2e50b164bfa05acf3f016a0f9479540b59e8e02d470282271d12101c7a68f3f0c0e08a40aa8f4b1e6e012c0d783c30a6614ec1ef8f31272e3d0c34f84cf046106be23c8f3f04523cdc7a58f43099e02d4702804b07be3cc4034824509ba1a7c26d81af11b61c1c88f42459e7e089c74484071e9a181c118c011017e2dba114c22708063a22113c0b51c0a12dc767804b044e088c1148cbb1dbd089e05a8e05044e3cdc25b82b51d9d089e2008f4d1e9602d470284b71d9e089c79f8607016a381425b8ecf0096379c1ef82450f021e243c28f310a5a16943f987f1106601a477685c503ce026c7a3802d01de08c41e18533271e4e5c24b8f43088613ac21f42318a5a118423c8f430b42110420a84e7086d08b61118018844f08cc780415580d23cc41ef8f3e816b0fac79f40ab8326064202ec063060d010e09d8508802717ac8b9400b8686027c1ed800b05ee089c179805d0026352415e8d4280270bbc17b80131bca0bcc04f83db044e002c1d9846108d2017c6e784c3094608b2009c3db0016089c04f82f300ba0bdc045823100861e243eb81ff037201341d9815508c211bc6e9805f01fe366c26584c3015602d42088012844f0bcc1118019044d0f6e1ed8425837206a407143db86860c9c02f848709950d0e3819488845b0f6c6d14207845a081a07dc487008e04a407d917b128e0f0c29a8cc323220c9c999832307aa07541a180df04be1c0c28e434383aa4a0c5e3801126ce32448d383072816))))) (q (q (q (ReplayFast.packedGroup 6 0x42fc0bb9108832f1184001800105da0b7417a8197216642f484690c10a96168c0d941978aaa05dc885909d20ee18240df40638806018a0afc2ed096e0bcc0af840307d637ba0afc1a502be12dc176819707d639220cbc6070aaa057c8c8846100020b740bb9095032e06fe36586250377193c308884682bf0bb48c88461096e000416e8197034a181c2d183eb037605dc365815f1c7d06ee7288e3503671b240afc62502bd069600182ed096e00040d28177109906961f58e72832f0bd417684b700020fac14c81771ce906460b4800102ee12dc72e800102ee0fac86e4169896e0bb4643416587d239020aac1c319e5041e365855d0365000e0aa8003047e40aa001c2f5020e000a0aac27903ea047a083c8a1043900c600883bc80030bcc25b80010062380c1f58f3c806312dc17682f3000607d40189191080e279402e83eb1bf637b4183403185e60ed41f582268007477408f400180020eec00185bd0825000600082f300063a141798001000639fc17a80b51cf23a1c740860d052a241c74140018062000c17a82f3016a0554365855d05da041c230864f1096211c3ac883302ca171430684e3000105960318000820f46441798f2507be3c84a3683eb1bf900c600182f505e602d40aa86cb0aba0b7429686250c4639ec78585c7106e1d643eb81070f4e3c0c2b98f0d08f20f0c6fc8f0f02f200c2083c2f505e602d416e862508c2041c8c88f02820f14b417a82f3016a15740aa86cb05ba000c3128e7b0b8e20dc3eb82051e1d029e365855d0b4a2f04418913101da0592001c00305ea0bcc05a81550d9616f417686ed014e09ac08385a30b7a3bd430b81691e65041e053826b05da16f417a86ed05e602d40aa86cb05ba041c3128eef0c2e3c240b4c60d16f5041e17a82f3016a15740aa86cb0b8e20d441680a705da16f4376826b120a24048b1858f0c95029e17a800305e602d40aa82dd020e11848c880a682cb189412540a78d9615740b28169014e0cb4781846f1e1d05a6791846f1e690596775846f1dc9041e17685bd05ea1bb400182f3016a055436582dd020e05940b481910b8a3b8c7838f09106244c43ed8cb103be341c7698289082e4b3478241918d9618943a9815f0b463b9a0b4c2f505e602d40aa86cb0b7a07d430b8b7a82cb041c3068ee90ea63c220b0c0d303aa038a001c2f305ba100c0b0800305ea0bcc05a862505da16f4376840302aa1b2c16e81651e523c9430385c5106244c407681691dca1694125416984d616ec1f98ccb16f65234147838a82cb0bd41798003016a11bc1f484b71c01000e17685bd05ea1bb4201800305e602d40aa86cb16c61d4c1358ee507ca3ba2001c09305ea0bcc05a81550d96157416e84610806058431287530c9e211442388330b8a149c2e386070a523ba479d80031e49058678183e51e11000e3a8826b000630aa083c1071ddd057e2ae85bf0c9d055617982ed02a712dc6fd82ed05e6051e1f58f1682830f7c78b413d88f6132a083c7531dc1003e00c800f047e3b0a007c22d26d602d42b28cd51df20f0c77e8461020e39e40c4800e820f100c2038ef71dea3bfc30385a30d9216fc93d400f9da215fc2b28623020e3bfc2008ef5001e16a400d8ee0820f1b246f387851066041c77b413b99aa14cc9cb41398016243a09bc30d242504be04582b6824f071c24441178972069207cc15f04a1036e2ea83c68037004400d40b785e20cca059d1770449011602283ec81430734097409987ea51ca04bc0bf010b00440428286812307d400880bb277a0df4042c27d0037021400d9486810b024404c8cdf012e051c0428019047a0bf41c383f11b3a1b6415c91c528e603dc16f805c810b02141b492988133024400d856b0a66025c2d88255003201ec49e81db047a0a8c4d98908812f025c00d81470122337c04c813726fa092414940998122025c3438cde812f02449be801b028e15ac2ee809707cd024609d8019063209cc47a801900f601f411185e10bc609c4136801b028e16c40c4801d08020f0c04884110786079c3a080a109220ce409381171aae02cc04c40a189020db204ccfab1d7242ec17d9102812301f40f381cb233e320c90d86fd0df61bfc23e8141037d021600c823d0751006e04280d100362fec048801b03aa02140688397028e079c66f856b244a32448c180e307361ce417480b902be040c07c81bd0926043c2634091a506006e04c809101ce0214068801b0bc6013c43982a88133024400d8085072e051c04b827322f9025e12481d28123006400d808501a2079c04885ff009e09cc12791a7003a0f1c2a68cd505a617a2048c08500cf03440c482a8803702dc2ee8085016e051c00d81e7072e03441748091080e025c04c91851592101405c912d00ce0cdc1c3406783ce16c40a982e90d6202141cb8147053a229c0338215065102661cb81470491025e00c80e10cee153448781bd0272040ca4e401b810a02dc2f18397012e16c40f385bd2436039c08f895f0446006c12c92e10132036c82486dd0dc21ec428288a902a61e3c11d856b08c2028200dc085016e051c2ee811f03ce039c2a685e3193a01ec03e88f51b0603441cb85b102a6006c42e889106de04f416b8d190401006e35883970c020554453838f003502de0428097016e09c4139917d003a15ac20080fb19aa) (ReplayFast.packedGroup 6 0x6c91a422796e620f45a24049850e0122112d0bd218242e47c481f9807e1fdc3c487630f021fcc692949709de45320f1c2451689052e05e8381029505fe0bd86f311e505ee0f1817a81d3039c07480d301ed041605e924701ee039a02dc05b062e004408281130382016c0b58319044213cc288881b0ed205140bf82370e1505fe082801100b60c6411088e70336070427981130a2220643b9817f069a3fec106821702b2006c0fc86ec84432a845b982b1168507e67fd81f9022605ac17b86590cd214e412d9337166613cc3048f48820b016c18b801113a6013c4e38561056206744d8405b80b6086c110801113a604141589307138d088602d821b003208840088b7305620ab45a193071625088608981c111ce13cc0cd81310a2220640088773164e05f415882ad013e2c748ba8b0680b7016c11084f311ce04c40088b270e520704089851110361da40a2807703fa190c1f484768443044c0e0804f164a0044191832703f608845ba405b93a2270c279801113a61bc440d8851009e0c8c19389c70ac227541c3838d0312190c02d4221870e07fc486421b93622a849ef8a92841f1ca488a88e6834b182475e400588f6001208bc1170dfa1bec0d242058446238a0d5d23503fa086a0c5c223094d049e0c58289012d048e04b80110356166c5c840978442048c1bf8001012d048e11080d1041e00648c781ab040a004463d8225044e0ac40938a01134e048c21a82e4824f1cb41038126844f0e643bf42258022166c60341ab8442083c1028aaf01a206ac5fd8ae88357034400c918f044a004428681ab1fe5089650d839908b20d3c5bf8ac4844308141078a9b00222d7c39589cb024e1f2c40f87c70ed2071c23182c516b22d74173859916c1083e107801116be165c1938b60814302848cb421d80020902107c209040a083c63d83270439048e0918a00843b02441cc801108a908560fa8084841f0c9c0088b930b2e2e42103c7cb103e0b12102c207040a0c945c48b3d064e006405f917c840f081c9838323155e00442cc8b90840f004416c420597ae4c1c5c941bf88f206fa100c3df1d35001e003894a80b7001c02d41fd800e09220efc00704bd077600383c48203001c08040a1800e02820edc007105d074e00384c08397001c3c941bf800e12a2046c007011906f600382208377001c67b41b9800e184a081c007020506ce00388628363001c28241af800e06f20d4c00706e5069697d844522b9065e3478c388323300c6078bd506b229da0b4c015209e410c2b38f6882cb07f46d98501180a13d460040238032008c446415f93aa054e2cb89d2828f121494b4095800e02541334141838e4ad209cc30712ee15d208cc1390031041e0e093ba81e34f2c1c682bb0c86018a06ec2bb2795030e0ea820e8127001c045813901be03842a6810100c5022600384a30509019611180190002381a031c0010601017e97f86d9053d005600a8153012d005678b8ef1035e004400a8f1f0c1a0fac6fd8f1b26d602d400a8f1f1e3a1bb490240159e36017c0318ef100ca005411184011e2a101c73e936b016a155ca4c823f1d8901960a38dfa80c70504789405f835e3c5a01cc62308da03cc315403381320fd43fc400b843a001e02f8007037206a41a180e9080e002c075842504461c54019886f01ed00ce019800708f21214230800119a6370c6df8dc7194201946db4033837206a407187030352017c28e9332800f47ec04f800680130a94143400780160004044400589464ed2001c0111375000625b800305da0bd403180dd000a001c7308e6f1caa39dc8c8860708c21bb40008df50c2e39d43678a8d01862dea000c2f500020b743ff8008800f000416e82f5000a002407880dd00c6000c01983eb21c244348c8846102321d7c419800703623afa003c40320f6506487d400580c6000416e8557000a001c01980392322118404986cb18c212941f59099120e426a049c2ed007246442308001000e00cc002855700c60b7404986c9094a0fac846409385da001c1f590bc807312dc1768c870002001c01980050aae037403182dd0d9600e484884a508e6437201cc3eb000f12dc06e8557000a00e41768e451cb2181c16e80010006018c71b862501e21b2c20984091cba024c2398869094a1d4c4228847000e33fc419826b28d630aa01cc005096e0bb401c86c90d96394201cd19108c200142ab84b705da0b7401c8e351c96189430381ba807346442308005020e241c01c41078aae12dc16e82f50a1e193c4238833096e000c2e292eb0c0e38aa01cc557096e0b7471e8e690c4a181c327884710664552002c4b700060bb400280391ca61b347394039800a000c17682f507d642fc3fe9108800b037425b8003000a13e486f40058aae018c25b800300020bb416e82f5232211843768039020e39047298e210c4a12943279135000900e68c884610aae12dc001800105ba185c0838e411cda38c4252860f00722dec1358df2820f155c01984a507d6427a06ec2dd00020374031914f0fb21d9440a8003096e05940af800101ba453c3e988330faa20b423a810682bf0eec0b440dd85ea0eec25b80dc80c70bd416e82ed0002000c25b80630322057c1f28e4b1cde38e473686cb08ea453c31284d682bf018c1f4819080c74644001800105da0bcc0af8063032e)) (q (ReplayFast.packedGroup 6 0xf7c593867916d100de01a936b0ad600dc2fa82fc806f1004a3940358802101c2b58021002200dca438035258a0bf4a394037a90e03dc85d4035811600a408f88f501d203dc03d81a707fe0422014c19300b90086010804b198646440088015011600642a5807b178e2d7c4e98113032e0c1a010c04b198646440108011128e2f1c19383d50646152c22e8b788043006400bc08b0ce24d12002d075000200140108061048217bc01a4005805200dc01a827b00c200840028017028e415201bc061006e0154713403785ee41ec01b8f710ab601841ae802101fe00a42308e2b05de0b7c0949049206e052c68886250f0e20b401a84a3007207dc325403988c21a3432384c52352251201bc02100c2241c713403580c202b2014c0611c56000401e8035206e008425180611ee200a42ad882d20aa11e4263868d0d324d7c83d40358042128c030845b08f24152014c78700c238ac6888f70804300040308021006a41ec242846106ba00a201ac02100c200dc0008f7101f6121c01a8ef6806f41cc311802108c21e043c387f3006e121c77b907701e630bc21f906d092e100c2008e9d02ee41e201bc7890fae008423080611c56415c01b8563077d0086839811520f600047b8856500423bdc07a87810f0e1fcc416803881eb008477b80011ee2045483d8061006b0d743fb402180c238ac0008f711a2201847158781200a1fcc8398115000201841ae8e2b1ee200d483d82df206e41dc01080f51a4a41b4364840120f1045608a907305ee3bdc2339076822b018408a800106b9045608a8ef7258a03ea08ad0730236415c8c88f7105c240dc31680611c5634442ad878127d61fcc08a840320ee30bc836411b877603ee82a8061845a0184014806120ae03ec77b846108ea41ec34c84c701f63bdc030905708d60cf4839406181f64dac13d822d01f63bdc00c823f1ee24dac83d87f70f0a20cc3c0878d0e8a156c01f81891f9615fc08d8cd508f204ec2b5906120f2018499381b7209204bc34684c7092e0f2c2cb82ab22b20a5a08dc22d01f6006411f936b034641da07dc2f720f603ec82b811b08de41da08dc4b71ee2006407d820520ad03ee08d82ef01f500a682b8001005104be0f68787105a4d7c16d9036822b3a740b982f12091040600e800108220f542de801b02020d3400c8189241a0c8c08a859703c6057a080c01b07aa0004208807700320624906832300f601f400d801d0b7a04540808597020a120a08ac9d516ea04545a34101860e14540af8101064204542cb8b7b09062c9c09780c90ba504565bc8b17086a0452072c01901c9032606493368203004458e89c7251e2d12066c54d01be0402034c4bd242d009e0e487250a2e206c40093c30ed20f8c92d4025850e038c055400780d2012c0128027000e08340668007041a103a003c027004a01a402580070802033600d8356800f00640668c910102088c000800705c63dc402b841507f23dbc65c8db4841b033464883f900ae3a72003c0190446001c751855b2771001e00080071f764dac7da400780023de4003810d041a04ec7d980f308da083c7db821b0b06104411083cd01a651cc2648403192108867db813b1f6611b4079862300d20f4424b84b9087e015c3fd91330eca1c5c749421b8c46006411e806900020f4c9c7849709763a3c21f83d90ff61fd4a39875b1066100c27f420f800e0004034820d02763ecc23680191ef208f47ac83c3024614cc14583d31eca0a8c9b39332800f0064034800100963b341078461078614cc1e9924701a6001c0ea93331f69083e00c80011ef23b3474780111f6a121c5af82ef076d08360008fb483f31a840d180a91d1e182488681f921fd068e839907b1ee207e477b41778d9220b4409843d091e1a343104159a17e1b2485e40b5816a10c45078be5184e322c60a40b593fa2f3c5ff8c8b17dd00ee0f593c71d7e00ec0f6910d0c121e1441985c50f121d6488586cf21820bbc43580b481c7004407183250525055e18b8b2681c70044106815904763fec00c829b0512055c12680e3049208840bb8b4503462cd42b8830708963c9c7f9812309760bfc06341a3834616cc18341a380220c845bd8369111505de00882490442038c0ab8ffb051208340ff81770562068c09184bb153a0b1440d87b506364cd454941a3802209241108435034605dc15880110492038c1068ffb02b20a6c00c9197060e0c6c10d41a3849a00441248221086a027c05e820f060d05de0088ffb003205dc8c18b4282ef2a5c21a825081c700441248221049610d400c80111ff616cc1838249044209340e4820d03fe2d145518b7901c62c9c8c3926f121a206c0bb8fe681c70044124822100323fec2d98307168a0c845bd8b79023e027c564820d02b20a6c071817b042e068c12285790a6a16ec3c88b6e84970044124824d1ff608341258217049e156409b81a38022068c0e6823927624cda127c24d0496092412793d5152e004412480191ff616cc56483070e160d3c13b425180320004706424f8b323d4a126c011138e26c415889d2849700441248221041a07fc1258f53278a4742125caa3164e50845bc420f822613cc1074249803200448c18ffa82af006400080110476087c0ab42458032047c56493b1199508ee00d815883b7076c137821884574424365910a8453) (q (ReplayFast.packedGroup 6 0xc945938b790bf646945af4047808a2dec1838b73064a2de40ec881b0ed21ed418b8323164e2a8c992822f10b501161838045008e0c945a24047a5062dcc0238b5f00a62dbc27480ee808f00241644045808a2dcc02380c316bd011e0228b7316f20c1c0048113008e2c9c08387690f8e05540eb8b44808f01145b9873316f2011c1838099062e2d1407284ed00962dba072c44b0359026635893b1279e0c140d8816316cd012e0228b730e66011c3578135036101165bc830700120114089843b1036208c3b487cd22ee2d140838156808b00245af8045164e012c41187cd22ee0c5c5a240458cd60024022881b0097073c94f805b16dd01163b487b510b6041c9e5810d05760fac03183750089011e18380090d1219fc5938b790262011c5a281550f8e1da424e8b5f01862dcc09683eb10b5011e3448b270cfe1c141838375029204c40b8941f06f62d7a004c0090632038a004c0e3064e02645b9804b25760c1c07d91a9168a070c3998b2716f21c9c07286b113a604c407e8b5f09f6044c24e890d0c861d9c3b581ff0dce1ecc42a93cb01e20aec0048047068903f6335842c81cb02645b9804b257603ec8d48b45266e039207dc0e324160d34072cb2701c60c9c000845716f1012e04c8b7301f6074407189d3064e2de4000804b168a2c9c02185d3069a03940ad91c1188216e207dcb2701c6274c1938b790002012c5a282390ba503d601b8b44813302640258b4481e703bc5a24099808603bc1cc80f3060e13a45b7804f014202645a992bd069a395c07240f38a1a052c5bd84e716de05740829345069a1542077cbf51fce206c3b4885101c60c644e98b27028201dc0fe8643071a1972072c399266e2cd40a5835116f5035e0a58b7a819b0044001826515b1014e25d80528193202c92840a38146038a062d3db046e08cc70940b38022000c56c8a2105aa2c0a056c159218102ae0dc8120806b00d400c40a18086158204bc4b9022d01fe045824680b71434357802b0cd6512409a8099018d008e552802315fa50340088b0115b6016c1578ab300462bf463d80e280b7008c57e92830022016c03f801912d501fe008809715b62c04395802315fa0d340508aed01562c1402d816b03a226f40e383a10f961fbc05e92251a521bec37f84c700fe13ac57c815d0132495c6998d2115ca0fbc0d480c524a901fe75d807f0b7a104c1ee91911f5901fe03f92388157008c9418afc8143008c57e92830022016c46780e4812f0044580802315fa10c40b08ae48047008c04b80370022016a04bc097154a0044580837915b602841578b7f15650286552837915b6004458080231446071428682070165025e552809715da2b340118a2306f226f47938ada812f00ac5524023954a025c002801101420ddc05d802281432c0456d82af156600640cf4097802210d45804067903620643b487730286066c0be406189de31cc92883590b7a0fbc04f840e80b726f45808b0515b6288c1aa81c700b62bf41ca8435245a0abc01e860915660d4c7d08acd188a2be202dcadb160a2c040b08ae50862016c5598c7b1549016e1aa8deb055e16f46d38aa50f9602fc3f7935b081d014e33f861c809b0f3c0ca40478b6231a41304009809e00242c080fd057d0026023805300aa01341778008808f038c023805785ee07f2025c32301c5012635880c8808b4aac0088b44807b2de45a3803d24d1010e01e9283007a052c18380e3009e0e1c109923500224b8c144804903fa19ac3348659012e14e402d825b007f4b84063403da60e038c02481fd0c86010c025804f007e0e1c10881ff01a20044971803d16f22df45a3804516ea0b14190881b060e1ed4050933516d5012e02189d50022054a024c04f00cd01160278c98807f038c027819d007e0c9c5944043864e038a01fc04f01c606740088597164d00f699287b3109e165c1c68b44806f000401b80bf06e2021201bc32500220c8c149403583d20182012d47301ed00869669209085500560108043091600549b580010079005601080430916005423f936b0002009401a808b00320624201948700c203dc84690b91f1242fc8598fdb0c5a00fc01b40438042010c24380448087010c022d0bb004a521c02b40438042000401a80770022010c25c84bf0a962f1c5bc8b6913a61d348d48b4480870084012822d08f20054000846101ee089201bc57f075d004e009859703050096010808b004a00dc02480ab0782012c20185f9104a010c248844f088e035c141404388062094386804b090206d402180fd081a0112055c049006e0094010808b08f20f040da801900c3038405780cc809300942019472808702bc0d0403798ce022c012856f0806012c01088250d3e4daca4392c5006a185c2a590c5011650cc32d80130bf2063c3f24025800200841e0806126ce00940258037004201242438193006a4dac376847907ea0fdc1fc84610116125c02183cd0a9a0a1c29c80ef0c3e0d7c8658f8d1d5a430c642921880c34d9c02484110991017614380aa804b00840248487006a0092024c01900924b1401e4049844600d42a590c71d56431486487e71f1500f601a8048806f103c01ac035080e085408f4035880e15ac010803526d6121c01b8011005203dc39f84b90073006401482fd00ee08a40c980ab0a4615840e083190c1e) (ReplayFast.packedGroup 6 0x121c96280552322330c034840f00d601b488691091f5e0cbc0bc878705661efc041835b205e0cac14391be80db0054243919100aa330c03480050c2e0a1c023406b9d223af416181a5000901a60338015090e4b1402a9191117e14dc2a98cc3080601a48869133221243e4035902f03de1e043c387db105a340ca3c84cd23b243fa035c01500aa121c6619109232244cc962910d0806019c45f85370a6a154c0f78787105a51e403690fe80d3005424392c500ce464445f85370a6a154c0348fb108063e9c7d69139106a20b40358f6300ee3ea4232927a80ef100c243806d81fe4764920830b199501ae05382df1efd01a602582c280cf005424380552322330c7c48067217e152c1614067802a121c9628055198602b200ad2c500260054230848121760004883805909a63eac87e87e903dd005600a92c52322004c8838fab220a1b2c16183a5000901663fe822a802b00544b340538c2e09049758002809b3a3c002404b8c120012017c001045a0d72014c0290057004c2094029817e00a400990de805316f40028617008d008e3038ea28017004c0058280803b0b84085401b805e0a0200bc03713fe2f540e38027017e006c6018017181e4a0c603872d029629dc67388230f9a0e8c0528126802f006c60186a517aa1c8435f89ff038e0074093800307461f1c3e587c50ed21f0441d802314ee06441aa84ef0096005c01582a08047009c4ff80790836051200ec01b1806009c05f8bd50d4a1c844ff81c7042a02441a68a7710b2054427787cb0f8a07cc15087750f8220ec08881810046494200dc01d14ee2f540148c0f004e02fc4ff81c702461dfc96d8c4d199a1f1c3e587c3181a2fa43da87bb003633a40988bad02ce2efc94d8243002602c2014c0270f320824292401d804e05743b0401b829e05445df8c0306ca059ca4680dd1759005e0258edd099e31ca009c011002e014c00980010482101c00d831900da002200bc013080e005c08040138036005c029822301ce360c11f823d0052036c00e85e3010a1004193809105de013402c8bd319aa1374009404d81ce01f48928461047a483411f8d83044603dca39870702de13844c68cd5103a004c2ad8ea10e3a401a01ccec91d022604774402981ce01dc01b8039000a028400d8053047e009c11e920d002e07ec3949151021a2f4c0bf8d8311ea04042b5840119aa00a447e809c8073039c00b80f7020215ac200859128e5005e00b81d5250600dc0298223244a313428d86ff045201342b58407080222fc033823f00fa33541e188f51b0611440ee8039010a0b6c2898069132a165c1c9838307120ec424f836280d30f0c2308cd5000a20740079223269a1e243b187590582080201cc04d03aa146c2b58067078611442038d8326d6489445f86fb002e4a0c01b801b11a200e2033c04d03aa146c626928300a607f468284851af1013602992250dfe313400b9283006e006c00e944300ce1014214806903fa15a41788d7905c201fc2288139009901a6625800880cf0754941801d28864d9c6c181d30011005e02980bd11fe0bdc0fe82ef002d01861c8834080a7004402980190a81016e0c2875707ad014e08f840701c600647134021843201ac0104003800600dc56c402b8222008e8b3831c8007028c02d8a2100062bac1cc802b00a6008c19480cd0186025c25c8b0315ee06648a4402b80b6288457d802b16060d54095402b80062bac0158aa280b7000c57583490239000e0338abb00b62bec030800315960534a1e400380ce2aec02d8afb00a6008c03092bb1606191c00181d5038e0d24353835104160cc433984eb15e62bdc09f86d702ba06cc055406780b62bec029802300c24aec581864700061c9c0e3867502da082c52e810d06a2038c0928aca80c3016c57d8399250602ca02dc05b09e6129c510405b8006071c7f38bf501c6047c04f80bb1442044c03340538146016c57982e700b62bcc00c8afb0e5a45dc18887cb085e207c5718c811442142c1648ce716062bac0298af680b7000c099805b100e018493a831b1575018603087c70ed2000c0e3925b07c20c446268afa80c3000c0e383a322ee1c8457d92831605016e00181c70f9a1db41d191770e422bec581820325762bac9e48a20809703246d34009935633f4208801119fa00dc025801d001200f49418100809733f449e8019047e0a3491480090c6a00dc11688e308c2132c941803d8b2e00f2023c609001101163498138804f012c4e9804716e607240228b69004e0fac118404b96f20c945a2804716e603bc02d834d0096018463a8b6e80c3012c0238b7309ce035a02dcb45008e2dcc00491e500960d2c0a58b7b09e204745af404b808e2dcc004830701e613cc27a84e916be2dec5b783b900b64cdc113404793a601145b480090e7e2d146458c4d16f101164e980f5008e2dcc0308b79001245dc3e38769025a01140e68069018e012c03b808f10b62c9a030c04716e60114004832500c22d12034c18b154501860828310809732040634047806e011402384b91a51011e5a281c7008a4aec5bd800916be011c5bc864714ba19d459383190525011e0348045860e07040228b7b008e2d1411c804b05aa2d7a025c09916e60184025409989ea03ba030c0091b4e1f2c3e080608097025c5b74047808e01145bd8307062e)))) (q (q (ReplayFast.packedGroup 5 0x31ac06080bd05e2022c2a680270052152a011c025004600aa012c007003201f40124023800e006403e80bd004600960a394868047001c1788007002a004c0008019044602bc06f81d5001e00dc045854d020610240b48871016e04e2007d283001d005e17b8006801f003c003801510862cfa007c0070cd64d82003c015000a004c00b80070806003c9418cc90049003e0078015000a004c00b80070022009c0378403005a02f401a80e1006e00640318d9111b20d7c28e84310df61bfc468947311ca19da007c015000a004c00b80070022009c03780bd060e100c05780df01c2006403e8037047a079c1518d5f01ee19dc9209283189a06bc0878431016a13bc5a7400791ea360c00381bb002200540028017001e0f04295802701d24a0c01b818d060e10c459d8b5705aa2722007c011004e0054002800701d2005c00983c3290e121c00788ff060d001e00b8015000a00641118001002600440e68007004e0c1c01783c1131a003e243800f00de05d4011402f8002001c0ea80150032088c999898c800f006411e8015000a075407b92e5034e005c964800700bd00b600c80af0059005e0158019015e005c016c2ef0125005e00b802b0026102406f80e1003201ec249849502061ab42a193970011005e015803501be490c0708015000200440ef9411002e165c020402981f204e2010c0150009006e97f8020802b006c02180d1001a00540738c9101b1005600a801b8036047c0148215003600a40738013096e107a014c0370022009c00d811f064e459200dc01b017e00a40718361043900a600d80bf0022009c0718009080e0e9404381fc803702f405f8307006e028407080df01c601ec03e817b0022009c027801b015e00b408c8103002612dc19380a91d1e00c408988e30c6a100c3f2942b086200a433581f88053004401e80268037088c0514015817e010a006c0bf01ce004c00d8001005e00540068ebd1f5e3cf41ee817522110036000802f081e00a475d8fad1302379c171902d0f021e1400680810b7603b43d28833000a032c9bc82890a5a0cd489482c7213900a600d80150052000401c804d00023a44764886b0eb620e427e8fb126d63eaa01cc01b002a00bc0148001081e061c0f687850f4a012c01c81e70b76026c00280191b0623d430480cb0a9a07c4144803b066a2272025c01b002a00bc0148001030e07b43c4875910d6012c0f88ebf26d63ae200dcd05003207d400c80bf077600440338013047a1364818801b0136108c1c3879c80cf0eec004405985e207f202ad2e50f390056177802900aa00bc9628015090e330c0338059005200bc1778067002a) (ReplayFast.packedGroup 4 0x64210831b01c600040098021000a01949ed83a72242006c36594048033038c00080051245000e0088003000e00540108435017e2a8200bc00504d100569418037000a039c00a92250df61bf40ea947d290e00145649263230603ac0678001002e445c00c81fd063206f4496848519f9006600280eb019e004c5648e6300420044194813719ba14f41a3809504fe011488c8026802f0014731808b04820ca418a82cb04e9005691286fb0dfa0754a3e80050002039c731918301d602340678015048224c200ac00500b2001456480e7017e01d41c2400f800a003c1f58020801f003c0008e0a801f003c71282331c96321c00981eb00a6394c303896710da021c2f78e511caa0a54726400f801e004ca13400f8022004c72980471c4900360028d0480170014980400781ce0016002800f0026103a002c007001e0064002800b047a004c25b800d0b76026c02a879d18f603da007c0bf0009001e00280bf000a12dc00985f2800b00540098001000e005c00282f100b9001600a8005004603dc0698007003201ec03e800f028e319c20180af084e0a0c37582f101160682007c015000a008c07b80d301c2003c00380130022002459f8089004e00cc03780bd06bd008e003802505ee008a012c00f000e00dc00c823d0026004406992e526ce)) (q (ReplayFast.packedGroup 3 0x54313816500c1003600a80210022003401f401f81a200145648e63003600dc00c8329000e172c05f80d48037001c05f803700320004194800301c60bc417782db0606004c00280c5074e018411a82910c4a23c48b54019800e02fc00c82db000e000c012831b01c60004346801500260084002801100ca4f6c25583a7046a448400d81e10c4a002420180610d92192c41685b70636448400480af03ca000407180130956001409a872f039612b48f5869d03b606ac00f8577037e0eb429885a50b4601c200cc0070006009401b80150026008400880190046012443d40258d32199c3328051002d008e01b80150006) (q (ReplayFast.packedGroup 2 0x2e40fe800900e60074002800303fa005c34c801502790036002800303fa15bc0458015002600840089297001e50cc32d810900b5000e01b801900020ca40018015000a398c006806506264b340048a35043d003600d803700320ca400f830f001a217c0458217000a2b245c18539291a26bc00980010006) (ReplayFast.packedGroup 1 0x160004002805900050006003800306460002003c00500ae000a000c001000e100c05c800c8003001c0008005000609045648e63015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32312 : (runProg 6 (evenMask 217) (s32312,get4 s32312 0) p32312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h52 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R Z7403 u88 88),(R u1 Z4 1)⟩,⟨Z922,(R Z5041 u76 76),Z922,Z922⟩,⟨(R u102 Z1956 102),Z5843,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z6744 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z194,(R Z4104 u76 76),(R (R (R Z7557 u44 44) u88 88) u110 110),Z194⟩,⟨(R Z1125 u88 88),Z5185,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R Z6894 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4309 u22 22),(R Z7822 u104 104),(R u65 Z446 65)⟩,⟨(R u90 Z1339 90),Z5310,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6272,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7094 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4698,Z695,Z695⟩,⟨(R u90 Z1545 90),Z5447,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2607 49),(R Z6542 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3488,Z7225,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,Z7462,(R u65 Z26 65)⟩,⟨Z969,Z5070,Z969,Z969⟩,⟨Z2002,Z5869,Z2002,Z2002⟩,⟨(R u49 Z2917 49),Z6791,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z4146,(R Z7617 u104 104),(R (R Z268 u8 8) u22 22)⟩,⟨Z1174,(R Z5204 u22 22),Z1174,Z1174⟩,⟨(R Z2214 u44 44),(R Z6142 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3125 63),(R (R Z6955 u88 88) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4362,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 Z1429 92),(R Z5345 u22 22),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R u49 Z2509 49),(R Z6334 u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7128,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4904 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1630,Z5605,Z1630,Z1630⟩,⟨Z2700,(R Z6584 u44 44),Z2700,Z2700⟩,⟨Z3542,(R Z7258 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R Z7500 u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5091,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2108,(R Z5974 u88 88),Z2108,Z2108⟩,⟨Z2961,Z6816,Z2961,Z2961⟩⟩,⟨⟨(R u102 Z291 102),Z4194,(R Z7717 u104 104),(R u102 Z291 102)⟩,⟨(R Z1256 u26 26),Z5247,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2289 u100 100),Z6182,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3183,(R (R Z7027 u44 44) u110 110),Z3183,Z3183⟩⟩,⟨⟨Z567,Z4472,Z567,Z567⟩,⟨Z1491,(R Z5368 u22 22),Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R Z6384 u44 44) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3316,(R Z7158 u44 44),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4937 u22 22) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),Z5701,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2775 u22 22),(R (R Z6640 u104 104) u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,Z7299,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R (R Z7532 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1071,Z5143,Z1071,Z1071⟩,⟨Z2136,Z6038,Z2136,Z2136⟩,⟨(R u90 Z3004 90),Z6847,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4270 u22 22),(R Z7753 u104 104),(R u72 Z390 72)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z5288,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R Z2345 u110 110),Z6226,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3218,(R Z7068 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z657 79),Z4548,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R Z5401 u22 22),Z1529,Z1529⟩,⟨(R u49 Z2548 49),Z6448,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3417,Z7194,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1825 36),Z5749,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2798 102),(R Z6688 u44 44),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3665,Z7352,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7410 u88 88),(R u1 Z8 1)⟩,⟨Z937,(R Z5051 u76 76),Z937,Z937⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5848,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u52 Z2872 52),(R Z6750 u88 88),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4111 u76 76),(R (R Z7563 u88 88) u110 110),(R u1 Z211 1)⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨Z2178,Z6112,Z2178,Z2178⟩,⟨(R u127 Z3063 127),Z6900,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4318,(R (R Z7828 u104 104) u110 110),(R u65 Z452 65)⟩,⟨(R Z1362 u28 28),(R Z5315 u22 22),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6280 u110 110),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7100 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,Z4710,Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5457,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6552 u44 44),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R Z7241 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3771,Z7467,(R u65 Z30 65)⟩,⟨(R u52 Z974 52),(R Z5075 u22 22),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R Z2027 u104 104),Z5887,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2929 49),(R Z6797 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),Z4166,(R Z7692 u44 44),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z5209,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2223,(R Z6152 u44 44),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z6985 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4426,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z5350 u22 22),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u49 Z2514 49),(R Z6358 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),(R Z7133 u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4916 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1659,Z5629,Z1659,Z1659⟩,⟨(R u49 Z2719 49),Z6596,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,(R Z7272 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R (R Z7515 u88 88) u104 104),(R u65 Z64 65)⟩,⟨(R Z1046 u22 22),Z5101,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2113,Z5994,Z2113,Z2113⟩,⟨Z2986,Z6831,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z318 15),Z4236,(R Z7726 u44 44),(R u15 Z318 15)⟩,⟨(R u90 Z1262 90),Z5254,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6196,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3194,(R Z7046 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4508,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1497,(R Z5372 u22 22),Z1497,Z1497⟩,⟨(R u113 Z2536 113),(R Z6398 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z7168 u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4944 u22 22) u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1783,Z5725,Z1783,Z1783⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6652 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3617,(R Z7311 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R Z7537 u88 88),(R u65 Z118 65)⟩,⟨Z1107,Z5147,Z1107,Z1107⟩,⟨Z2144,Z6058,Z2144,Z2144⟩,⟨(R u90 Z3009 90),(R (R Z6864 u44 44) u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),(R Z4288 u22 22),(R Z7761 u44 44),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u90 Z1323 90),Z5294,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2352,(R Z6238 u88 88),Z2352,Z2352⟩,⟨(R Z3226 u110 110),(R Z7075 u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z669,Z4640,Z669,Z669⟩,⟨(R u90 Z1533 90),(R Z5405 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2572 113),Z6502,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3434,(R Z7204 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4991 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5820,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u63 Z2811 63),Z6710,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3680,Z7360,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7434,(R u1 Z18 1)⟩,⟨Z949,(R Z5057 u22 22),Z949,Z949⟩,⟨(R (R u102 Z1975 102) u110 110),Z5852,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2883,(R Z6760 u110 110),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z226 65),Z4122,(R Z7590 u104 104),(R u65 Z226 65)⟩,⟨Z1141,(R Z5193 u22 22),Z1141,Z1141⟩,⟨(R Z2185 u110 110),Z6120,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z6910 u104 104),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z470,Z4327,(R Z7836 u44 44),Z470⟩,⟨(R u92 Z1375 92),(R Z5321 u22 22),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2476 u44 44),(R Z6296 u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3259 127),Z7118,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4718,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5491,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u36 Z2657 36) 52),Z6564,(R u52 (R u36 Z2657 36) 52),(R u52 (R u36 Z2657 36) 52)⟩,⟨Z3501,Z7247,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R (R Z7479 u44 44) u110 110),(R u1 Z36 1)⟩,⟨Z982,(R Z5081 u22 22),Z982,Z982⟩,⟨(R u36 Z2036 36),(R Z5935 u44 44),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2943 113),(R Z6804 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z281,Z4174,(R Z7700 u44 44),Z281⟩,⟨Z1200,Z5218,Z1200,Z1200⟩,⟨Z2237,Z6164,Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R Z6996 u44 44),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1464,(R Z5356 u22 22),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z6366 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4921 u22 22) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5647,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6610 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,(R Z7277 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7520 u88 88),(R u65 Z68 65)⟩,⟨Z1053,Z5124,Z1053,Z1053⟩,⟨Z2121,Z6008,Z2121,Z2121⟩,⟨(R Z2991 u26 26),(R Z6835 u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4248,(R Z7736 u44 44),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1268 90),Z5260,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2312,Z6204,Z2312,Z2312⟩,⟨Z3198,(R Z7054 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4526,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z5393 u22 22),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6412,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z7177,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4948 u22 22) u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),Z5733,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2789 102),Z6666,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3632,Z7321,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4052 u76 76),(R Z7545 u88 88),(R u65 Z129 65)⟩,⟨Z1111,Z5171,Z1111,Z1111⟩,⟨Z2154,Z6068,Z2154,Z2154⟩,⟨Z3018,Z6873,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),(R Z4297 u22 22),(R Z7780 u104 104),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5299,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2360,Z6252,Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R Z7084 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z683,Z4658,Z683,Z683⟩,⟨(R u90 Z1537 90),(R Z5411 u22 22),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2576 113),(R Z6518 u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3451,(R (R Z7208 u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R Z887 u22 22),(R Z5006 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1894 u38 38),Z5828,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z6727 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3694,(R (R Z7379 u104 104) u110 110),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7445,(R u65 Z22 65)⟩,⟨Z964,Z5065,Z964,Z964⟩,⟨Z1983,Z5864,Z1983,Z1983⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6779 u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4132,(R Z7612 u104 104),(R u65 Z238 65)⟩,⟨Z1154,(R Z5200 u22 22),Z1154,Z1154⟩,⟨Z2203,Z6130,Z2203,Z2203⟩,⟨(R u92 Z3113 92),(R Z6949 u88 88),(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R Z484 u26 26),Z4350,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5326 u22 22),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6316,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3264,Z7122,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4726,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,Z5504,Z1606,Z1606⟩,⟨(R u52 Z2665 52),Z6572,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3522,(R Z7252 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R Z7495 u88 88),(R u1 Z40 1)⟩,⟨(R u92 Z998 92),(R Z5085 u22 22),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2083,Z5962,Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R Z6811 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4186,(R Z7712 u104 104),(R u102 (R u72 Z286 72) 102)⟩,⟨(R (R Z1208 u8 8) u22 22),Z5243,(R (R Z1208 u8 8) u22 22),(R (R Z1208 u8 8) u22 22)⟩,⟨Z2269,Z6172,Z2269,Z2269⟩,⟨(R u127 Z3165 127),(R (R Z7017 u44 44) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z5362 u22 22),Z1478,Z1478⟩,⟨(R u113 Z2528 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4933 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5660,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6632 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3579,(R Z7289 u110 110),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7525 u88 88),Z88⟩,⟨Z1063,Z5135,Z1063,Z1063⟩,⟨Z2131,Z6030,Z2131,Z2131⟩,⟨(R u90 Z2998 90),(R Z6841 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4262 u22 22),(R Z7748 u104 104),(R u79 Z343 79)⟩,⟨Z1287,Z5265,Z1287,Z1287⟩,⟨Z2340,(R Z6214 u44 44),Z2340,Z2340⟩,⟨Z3203,(R Z7061 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5397 u22 22),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6422 u104 104),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3378,Z7186,Z3378,Z3378⟩⟩,⟨⟨Z811,(R Z4955 u76 76),Z811,Z811⟩,⟨(R u36 Z1819 36),Z5737,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2794,(R (R Z6676 u44 44) u110 110),Z2794,Z2794⟩,⟨Z3641,Z7345,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4064 u76 76),(R (R Z7550 u88 88) u104 104),(R u36 Z161 36)⟩,⟨Z1121,Z5176,Z1121,Z1121⟩,⟨Z2164,(R Z6084 u44 44),Z2164,Z2164⟩,⟨(R u63 Z3037 63),(R Z6887 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u22 22),(R Z7801 u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1331 90),Z5305,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2374 u38 38),Z6262,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3247 63),(R Z7089 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4690,Z691,Z691⟩,⟨Z1541,(R Z5415 u22 22),Z1541,Z1541⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6534,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3460,(R Z7213 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z905 90),(R Z5032 u76 76),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1901 102),Z5834,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2846 127),Z6735,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R (R Z7388 u44 44) u110 110),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R (R Z7404 u88 88) u104 104),(R u1 Z5 1)⟩,⟨Z934,(R Z5046 u76 76),Z934,Z934⟩,⟨(R u102 Z1957 102),Z5844,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2855,Z6746,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z200 1),(R Z4108 u76 76),(R (R Z7559 u44 44) u88 88),(R u1 Z200 1)⟩,⟨(R Z1126 u88 88),Z5186,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2172,Z6104,Z2172,Z2172⟩,⟨(R u127 Z3057 127),Z6895,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4310 u22 22),(R (R (R Z7823 u44 44) u104 104) u110 110),(R u65 Z447 65)⟩,⟨Z1341,Z5311,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6274 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7097,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z703,Z4704,Z703,Z703⟩,⟨Z1546,Z5451,Z1546,Z1546⟩,⟨(R u113 Z2632 113),(R Z6544 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,Z7226,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7463 u44 44),(R u65 Z27 65)⟩,⟨Z970,Z5071,Z970,Z970⟩,⟨Z2015,Z5870,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z6793 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),Z4148,Z7632,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1176 u88 88),(R Z5205 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,(R Z6144 u104 104),Z2217,Z2217⟩,⟨(R u63 Z3126 63),(R Z6957 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5346 u22 22),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u49 Z2510 49),(R Z6336 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7129,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4905 u22 22) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u28 28),Z5606,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2706 49),(R Z6586 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3545,(R Z7260 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R Z7512 u88 88),(R u1 Z45 1)⟩,⟨Z1023,Z5095,Z1023,Z1023⟩,⟨Z2109,Z5978,Z2109,Z2109⟩,⟨Z2965,Z6817,Z2965,Z2965⟩⟩,⟨⟨(R u102 Z293 102),Z4202,(R Z7719 u110 110),(R u102 Z293 102)⟩,⟨(R Z1257 u26 26),Z5250,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6184,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3186,(R Z7039 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4492,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1494,(R Z5369 u22 22),Z1494,Z1494⟩,⟨(R u113 Z2533 113),(R (R Z6386 u88 88) u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7162,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4939 u22 22) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1762 u100 100),Z5704,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6646 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3614,(R Z7307 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R Z7533 u88 88),(R u65 Z115 65)⟩,⟨Z1072,Z5144,Z1072,Z1072⟩,⟨Z2141,Z6040,Z2141,Z2141⟩,⟨Z3005,(R Z6849 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4272 u22 22),(R Z7754 u44 44),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1320 90),Z5289,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,Z6230,Z2347,Z2347⟩,⟨Z3221,Z7069,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),Z4550,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R Z5402 u22 22),Z1530,Z1530⟩,⟨(R u49 Z2549 49),Z6494,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R Z7195 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4980 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5750,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u102 Z2799 102),(R Z6694 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3666,Z7353,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7412,(R u1 Z9 1)⟩,⟨Z939,(R Z5053 u76 76),Z939,Z939⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5849,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2873,Z6753,Z2873,Z2873⟩⟩,⟨⟨(R u1 Z213 1),(R Z4112 u76 76),(R Z7566 u88 88),(R u1 Z213 1)⟩,⟨Z1130,Z5190,Z1130,Z1130⟩,⟨Z2182,(R Z6114 u88 88),Z2182,Z2182⟩,⟨Z3068,Z6901,Z3068,Z3068⟩⟩,⟨⟨Z455,Z4320,(R (R Z7829 u104 104) u110 110),Z455⟩,⟨(R Z1364 u28 28),(R Z5316 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6286,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z718,Z4712,Z718,Z718⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5460,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6553 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7243 u44 44),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R (R Z7469 u44 44) u104 104),(R u65 Z32 65)⟩,⟨Z976,(R Z5076 u22 22),Z976,Z976⟩,⟨(R Z2028 u104 104),Z5890,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2930 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4168,(R Z7693 u110 110),(R u72 Z275 72)⟩,⟨Z1187,Z5210,Z1187,Z1187⟩,⟨Z2224,(R Z6154 u110 110),Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z6987 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨Z1447,(R Z5351 u22 22),Z1447,Z1447⟩,⟨(R u49 Z2515 49),(R Z6359 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7136,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4917 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5631,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),Z6600,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,(R (R Z7273 u44 44) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R Z7516 u88 88),(R u65 Z65 65)⟩,⟨(R Z1048 u22 22),Z5115,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2115,Z5996,Z2115,Z2115⟩,⟨(R Z2987 u26 26),(R Z6832 u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4242,(R Z7728 u110 110),(R u15 Z320 15)⟩,⟨(R u90 Z1264 90),Z5255,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6198,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3195,(R Z7049 u110 110),Z3195,Z3195⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨Z1499,(R Z5390 u22 22),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6400 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z7169 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4945 u22 22) u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,Z5728,Z1791,Z1791⟩,⟨(R u102 Z2782 102),(R Z6654 u44 44),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3618,(R (R Z7313 u88 88) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R Z7538 u88 88),(R u65 Z126 65)⟩,⟨Z1108,Z5167,Z1108,Z1108⟩,⟨Z2145,Z6062,Z2145,Z2145⟩,⟨(R u90 Z3010 90),(R (R Z6865 u104 104) u110 110),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),(R Z4292 u22 22),(R Z7762 u44 44),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5295,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨(R Z3227 u110 110),(R Z7078 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z671,Z4644,Z671,Z671⟩,⟨Z1534,(R Z5406 u22 22),Z1534,Z1534⟩,⟨(R u113 Z2573 113),(R Z6508 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3437,(R Z7205 u88 88),Z3437,Z3437⟩⟩,⟨⟨Z864,(R Z5000 u76 76),Z864,Z864⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5824,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u63 Z2814 63),Z6712,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3683,Z7361,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,Z7436,(R u65 Z19 65)⟩,⟨Z950,Z5058,Z950,Z950⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5857,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6762,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4126 u22 22),Z7596,(R u65 Z227 65)⟩,⟨Z1142,(R Z5195 u22 22),Z1142,Z1142⟩,⟨(R Z2187 u110 110),Z6125,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3101 92),Z6915,(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨Z472,Z4338,(R (R Z7845 u44 44) u110 110),Z472⟩,⟨(R u92 Z1376 92),(R Z5323 u22 22),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2477 u44 44),Z6306,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z7119,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z722 u110 110),Z4720,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5492,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 (R u36 Z2659 36) 52),Z6566,(R u52 (R u36 Z2659 36) 52),(R u52 (R u36 Z2659 36) 52)⟩,⟨Z3517,Z7248,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R Z7490 u88 88),(R u1 Z37 1)⟩,⟨(R u52 Z983 52),(R Z5082 u22 22),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2038,(R Z5939 u110 110),Z2038,Z2038⟩,⟨(R u113 Z2946 113),(R Z6805 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4176,(R Z7705 u104 104),(R u102 Z283 102)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5220,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨Z2238,Z6166,Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z6997 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4454,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1465,(R Z5359 u22 22),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z6368 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7145 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4922 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5649,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6612 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3572,Z7281,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7521 u88 88),(R u65 Z69 65)⟩,⟨Z1057,Z5126,Z1057,Z1057⟩,⟨Z2122,(R Z6010 u44 44),Z2122,Z2122⟩,⟨Z2994,Z6837,Z2994,Z2994⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4250,(R Z7737 u110 110),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1271 90),Z5261,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2318,(R Z6206 u104 104),Z2318,Z2318⟩,⟨Z3200,Z7055,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4532,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1510,(R Z5394 u22 22),Z1510,Z1510⟩,⟨Z2541,Z6414,Z2541,Z2541⟩,⟨Z3372,Z7178,Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),(R (R Z4949 u22 22) u76 76),(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨(R Z1814 u100 100),Z5734,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u102 Z2791 102),Z6670,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3635,Z7330,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4058 u22 22) u76 76),(R (R Z7546 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1112,Z5173,Z1112,Z1112⟩,⟨Z2155,Z6070,Z2155,Z2155⟩,⟨(R u63 Z3024 63),(R Z6879 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4298 u22 22),(R Z7781 u104 104),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5300,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2361,Z6254,Z2361,Z2361⟩,⟨(R u63 Z3233 63),(R Z7085 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4680,Z688,Z688⟩,⟨(R u90 Z1538 90),(R Z5412 u22 22),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2577 113),Z6526,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3452,(R Z7209 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5008 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1896 u38 38),Z5829,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z6729,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3697,(R Z7381 u104 104),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7446 u104 104),(R u65 Z23 65)⟩,⟨Z965,Z5066,Z965,Z965⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6783,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),Z4138,(R (R Z7613 u44 44) u104 104),(R u65 Z239 65)⟩,⟨Z1167,(R Z5201 u22 22),Z1167,Z1167⟩,⟨Z2204,Z6132,Z2204,Z2204⟩,⟨(R u92 Z3116 92),(R Z6950 u88 88),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u90 Z491 90),Z4354,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5340 u22 22),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6318,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3265 63),(R Z7123 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4728,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u28 28),Z5507,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z6574 u104 104),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3524,(R Z7253 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R (R Z7496 u44 44) u88 88),(R u1 Z41 1)⟩,⟨Z999,(R Z5086 u22 22),Z999,Z999⟩,⟨Z2095,Z5964,Z2095,Z2095⟩,⟨(R u113 Z2955 113),Z6812,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4188,(R (R Z7713 u44 44) u104 104),(R u72 Z287 72)⟩,⟨Z1235,Z5244,Z1235,Z1235⟩,⟨Z2271,Z6174,Z2271,Z2271⟩,⟨(R u127 Z3166 127),(R (R Z7018 u104 104) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4464,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R Z5365 u22 22),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z6378 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R (R Z7154 u104 104) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4934 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,Z5661,Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R (R Z6634 u44 44) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3589,Z7292,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R (R Z7526 u44 44) u88 88),(R u1 Z91 1)⟩,⟨Z1064,Z5136,Z1064,Z1064⟩,⟨Z2133,Z6032,Z2133,Z2133⟩,⟨(R u90 Z3001 90),(R Z6843 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4264 u22 22),(R (R Z7749 u44 44) u104 104),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z5266,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z2342 u110 110),(R Z6216 u44 44),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3208,Z7062,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5398 u22 22),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6430 u44 44),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3380,Z7187,Z3380,Z3380⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4962 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5742,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u102 Z2795 102),(R Z6682 u44 44),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3642,(R Z7346 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4072 u76 76),(R (R Z7551 u88 88) u104 104),(R u72 Z173 72)⟩,⟨Z1122,Z5177,Z1122,Z1122⟩,⟨Z2165,(R Z6086 u110 110),Z2165,Z2165⟩,⟨(R u127 Z3045 127),Z6888,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4304 u22 22),(R Z7802 u104 104),(R u65 Z437 65)⟩,⟨(R u90 Z1332 90),Z5307,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2401,Z6264,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,Z4692,Z692,Z692⟩,⟨Z1542,(R Z5416 u22 22),Z1542,Z1542⟩,⟨(R u52 (R u49 Z2596 49) 52),Z6536,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3463,(R Z7214 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u90 Z908 90),(R Z5033 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1905 102),Z5835,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2847 127),Z6737,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,Z7397,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3722,(R (R Z7406 u44 44) u88 88),(R u1 Z6 1)⟩,⟨Z935,(R Z5047 u76 76),Z935,Z935⟩,⟨(R u102 Z1960 102),Z5846,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,Z6747,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z201 1),(R Z4109 u76 76),(R (R Z7560 u44 44) u88 88),(R u1 Z201 1)⟩,⟨Z1127,Z5187,Z1127,Z1127⟩,⟨Z2176,Z6106,Z2176,Z2176⟩,⟨(R u127 Z3061 127),(R Z6896 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4311 u22 22),(R (R Z7825 u44 44) u104 104),(R u65 Z449 65)⟩,⟨Z1355,Z5312,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6276 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7098,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z705,Z4706,Z705,Z705⟩,⟨Z1550,Z5453,Z1550,Z1550⟩,⟨(R u113 Z2633 113),Z6546,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,Z7238,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7464 u110 110),(R u65 Z28 65)⟩,⟨Z971,Z5072,Z971,Z971⟩,⟨(R Z2024 u104 104),Z5871,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6795 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),Z4160,Z7688,(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z5206 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2218,Z6148,Z2218,Z2218⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4366,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5348 u22 22),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u49 Z2511 49),Z6344,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7130 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4910 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u92 Z1644 92),Z5607,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2707 49),(R Z6588 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3547,Z7263,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R Z7513 u88 88),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),Z5099,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2110,Z5990,Z2110,Z2110⟩,⟨Z2976,Z6829,Z2976,Z2976⟩⟩,⟨⟨Z300,Z4210,(R (R Z7723 u44 44) u110 110),Z300⟩,⟨(R Z1259 u26 26),Z5251,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2291 u76 76),Z6190,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3188,Z7042,Z3188,Z3188⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4496,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1495,(R Z5370 u22 22),Z1495,Z1495⟩,⟨(R u113 Z2534 113),(R Z6394 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R (R Z7163 u44 44) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4940 u22 22) u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,Z5706,Z1765,Z1765⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6648 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3615,(R Z7309 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R (R Z7534 u44 44) u88 88),(R u65 Z116 65)⟩,⟨Z1074,Z5145,Z1074,Z1074⟩,⟨Z2142,Z6042,Z2142,Z2142⟩,⟨(R u90 Z3006 90),(R Z6851 u44 44),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),(R Z4282 u22 22),(R Z7755 u110 110),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1321 90),Z5290,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2349,Z6232,Z2349,Z2349⟩,⟨(R Z3224 u110 110),Z7072,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z659 79),Z4552,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1531 90),(R Z5403 u22 22),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2550 49),Z6496,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3420,Z7200,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4988 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5751,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨Z2801,(R Z6698 u110 110),Z2801,Z2801⟩,⟨Z3668,(R Z7355 u104 104),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,Z7415,(R u1 Z12 1)⟩,⟨Z940,(R Z5054 u76 76),Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),Z5850,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2875,(R Z6757 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z221 65),(R Z4116 u76 76),(R Z7581 u104 104),(R u65 Z221 65)⟩,⟨Z1135,Z5191,Z1135,Z1135⟩,⟨(R Z2183 u110 110),(R Z6116 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3071,(R Z6903 u88 88),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4322,(R Z7832 u104 104),Z459⟩,⟨(R Z1366 u28 28),(R Z5319 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2454,Z6290,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7102 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4714,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6554 u110 110),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3498,(R Z7244 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R (R Z7470 u104 104) u110 110),(R u65 Z34 65)⟩,⟨(R u52 Z977 52),(R Z5077 u22 22),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2029,Z5915,Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4170,Z7695,(R u72 Z276 72)⟩,⟨Z1189,Z5211,Z1189,Z1189⟩,⟨Z2229,(R Z6156 u110 110),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z6988 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4448,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,(R Z5352 u22 22),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R Z6362 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),(R Z7138 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4918 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5635,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6602 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,(R (R Z7274 u104 104) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R (R Z7517 u44 44) u88 88),(R u65 Z66 65)⟩,⟨Z1051,Z5116,Z1051,Z1051⟩,⟨Z2116,(R Z6002 u104 104),Z2116,Z2116⟩,⟨(R Z2989 u26 26),Z6833,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4244,Z7732,(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1265 90),Z5256,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2295,Z6200,Z2295,Z2295⟩,⟨Z3196,Z7051,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z619 15),Z4522,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1500,(R Z5391 u22 22),Z1500,Z1500⟩,⟨(R u113 Z2538 113),Z6408,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7172,Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),(R (R Z4946 u22 22) u76 76),(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1808,Z5729,Z1808,Z1808⟩,⟨(R u102 Z2787 102),(R Z6656 u44 44),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,(R (R Z7315 u44 44) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3915,(R (R Z7539 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z1109,Z5168,Z1109,Z1109⟩,⟨Z2146,Z6064,Z2146,Z2146⟩,⟨(R u90 Z3011 90),(R Z6867 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),(R Z4294 u22 22),(R (R Z7777 u44 44) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5296,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R Z3228 u110 110),Z7081,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨Z1535,(R Z5408 u22 22),Z1535,Z1535⟩,⟨(R u113 Z2574 113),(R Z6514 u44 44),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3439,(R Z7206 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5001 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5825,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3684,(R Z7363 u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7437 u104 104),(R u65 Z20 65)⟩,⟨Z960,Z5061,Z960,Z960⟩,⟨Z1977,Z5861,Z1977,Z1977⟩,⟨(R (R Z2907 u88 88) u116 116),Z6763,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4128 u22 22),(R Z7608 u110 110),(R u65 Z232 65)⟩,⟨Z1145,(R Z5196 u22 22),Z1145,Z1145⟩,⟨(R Z2188 u110 110),Z6126,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u92 Z3107 92),Z6938,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R Z480 u26 26),Z4342,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1393,(R Z5324 u22 22),Z1393,Z1393⟩,⟨Z2478,Z6310,Z2478,Z2478⟩,⟨(R u127 Z3261 127),Z7120,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z723 u110 110),Z4722,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5493,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6568,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3519,(R Z7250 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3814,(R Z7491 u88 88),(R u1 Z38 1)⟩,⟨(R u52 Z986 52),(R Z5083 u22 22),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z2047 36),Z5956,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2947 113),Z6807,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4178,(R Z7707 u44 44),(R u72 Z284 72)⟩,⟨(R Z1204 u22 22),Z5221,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2240,Z6168,Z2240,Z2240⟩,⟨(R u127 Z3163 127),Z7000,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4456,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5360 u22 22),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R Z6370 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z7148 u110 110),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4926 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5651,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3575,(R Z7285 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z7522 u88 88),(R u65 Z70 65)⟩,⟨Z1058,Z5127,Z1058,Z1058⟩,⟨Z2125,(R Z6012 u44 44),Z2125,Z2125⟩,⟨(R u90 Z2995 90),Z6838,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4254 u22 22),Z7740,(R u79 Z340 79)⟩,⟨Z1273,Z5262,Z1273,Z1273⟩,⟨Z2319,Z6210,Z2319,Z2319⟩,⟨Z3201,Z7057,Z3201,Z3201⟩⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨Z1516,(R Z5395 u22 22),Z1516,Z1516⟩,⟨(R u52 (R u49 Z2542 49) 52),Z6416,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3375,(R Z7181 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R (R Z4950 u22 22) u76 76),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R Z1815 u100 100),Z5735,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2792,Z6672,Z2792,Z2792⟩,⟨Z3637,Z7331,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4060 u22 22) u76 76),(R (R (R Z7547 u44 44) u88 88) u104 104),Z139⟩,⟨Z1119,Z5174,Z1119,Z1119⟩,⟨Z2156,(R Z6074 u104 104),Z2156,Z2156⟩,⟨(R u63 Z3025 63),(R Z6880 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4299 u22 22),(R Z7797 u104 104),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5302,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R u63 Z3237 63),(R Z7087 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,Z4682,Z689,Z689⟩,⟨(R u90 Z1539 90),(R Z5413 u22 22),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2593 u116 116),Z6528,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3456,(R (R Z7210 u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z901 90),(R Z5009 u76 76),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1899 102),Z5830,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),Z6730,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R Z7382 u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,Z7453,(R u65 Z24 65)⟩,⟨Z966,Z5068,Z966,Z966⟩,⟨Z1990,Z5867,Z1990,Z1990⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6785,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z244,Z4140,(R (R Z7614 u104 104) u110 110),Z244⟩,⟨Z1168,(R Z5202 u22 22),Z1168,Z1168⟩,⟨(R Z2211 u44 44),Z6136,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3118 u116 116),(R (R Z6952 u88 88) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z492,Z4356,Z492,Z492⟩,⟨(R u92 Z1425 92),(R Z5341 u22 22),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6322 u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3266 63),(R Z7124 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4730,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u28 28),Z5508,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u52 (R u36 Z2667 36) 52),(R Z6576 u104 104),(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3525,Z7255,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R (R Z7497 u88 88) u110 110),(R u1 Z42 1)⟩,⟨(R u92 Z1004 92),(R Z5087 u22 22),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2096,Z5966,Z2096,Z2096⟩,⟨(R u113 Z2956 113),(R Z6813 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R Z4190 u22 22),(R (R Z7714 u104 104) u110 110),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1247,Z5245,Z1247,Z1247⟩,⟨Z2274,(R Z6178 u88 88),Z2274,Z2274⟩,⟨Z3175,(R Z7020 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4466,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R Z5366 u22 22),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z6380 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3299 127),(R Z7156 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4935 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1727 36),Z5662,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2753,(R (R Z6636 u44 44) u104 104),Z2753,Z2753⟩,⟨Z3596,(R Z7293 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3874,(R (R Z7527 u88 88) u110 110),(R u1 Z100 1)⟩,⟨Z1069,Z5137,Z1069,Z1069⟩,⟨Z2134,Z6034,Z2134,Z2134⟩,⟨Z3002,(R Z6844 u110 110),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z346 79),(R Z4266 u22 22),(R (R Z7750 u104 104) u110 110),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5267,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z2343 u110 110),(R Z6218 u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3212,Z7066,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1527 90),(R Z5399 u22 22),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2546 49),(R Z6432 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R Z7188 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),Z5747,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2796 102),(R Z6684 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3656,(R Z7348 u44 44),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4076 u76 76),(R (R Z7553 u88 88) u110 110),(R u72 Z179 72)⟩,⟨(R Z1123 u88 88),Z5183,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2166,Z6094,Z2166,Z2166⟩,⟨(R u127 Z3049 127),Z6890,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u22 22),(R (R Z7818 u44 44) u104 104),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),Z5308,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6268 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7091 u88 88) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,Z4694,Z693,Z693⟩,⟨(R u90 Z1543 90),(R Z5417 u22 22),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6538,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3465,Z7217,Z3465,Z3465⟩⟩,⟨⟨Z913,(R Z5035 u76 76),Z913,Z913⟩,⟨(R u102 Z1906 102),Z5836,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2849 127),Z6738,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,(R Z7400 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3724,(R (R Z7407 u88 88) u110 110),(R u1 Z7 1)⟩,⟨Z936,(R Z5050 u76 76),Z936,Z936⟩,⟨(R u102 Z1969 102),Z5847,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u52 Z2871 52),Z6748,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4110 u76 76),(R (R Z7562 u88 88) u110 110),(R u1 Z206 1)⟩,⟨(R Z1128 u88 88),Z5188,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2177,Z6110,Z2177,Z2177⟩,⟨(R u127 Z3062 127),(R Z6897 u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4312 u22 22),(R (R Z7826 u44 44) u104 104),(R u65 Z450 65)⟩,⟨Z1356,(R Z5314 u22 22),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6278 u110 110),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7099,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z709,Z4708,Z709,Z709⟩,⟨Z1553,Z5456,Z1553,Z1553⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,Z7240,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3769,Z7466,(R u65 Z29 65)⟩,⟨Z973,(R Z5073 u22 22),Z973,Z973⟩,⟨(R Z2025 u104 104),Z5872,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2927 49),(R Z6796 u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4162,(R Z7690 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z5207 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2219,(R Z6150 u44 44),Z2219,Z2219⟩,⟨(R u63 Z3128 63),Z6970,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z505 90),Z4368,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5349 u22 22),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2512 49),(R Z6350 u88 88),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3271 63),(R Z7132 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4914 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z5628,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2717 49),Z6594,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,(R Z7265 u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R Z7514 u88 88),(R u65 Z63 65)⟩,⟨(R Z1045 u22 22),Z5100,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2112,Z5992,Z2112,Z2112⟩,⟨Z2977,Z6830,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z315 15),Z4234,(R Z7725 u44 44),(R u15 Z315 15)⟩,⟨(R Z1260 u26 26),Z5252,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6194,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3192,Z7043,Z3192,Z3192⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4500,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1496,(R Z5371 u22 22),Z1496,Z1496⟩,⟨(R u113 Z2535 113),(R Z6396 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7166 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4941 u22 22) u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1770 36),Z5707,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6650 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3616,(R Z7310 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R (R Z7535 u88 88) u110 110),(R u65 Z117 65)⟩,⟨Z1075,Z5146,Z1075,Z1075⟩,⟨Z2143,Z6050,Z2143,Z2143⟩,⟨(R u90 Z3007 90),Z6854,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4286 u22 22),(R (R Z7759 u44 44) u110 110),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1322 90),Z5293,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2351,Z6234,Z2351,Z2351⟩,⟨Z3225,Z7074,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z660 79),Z4636,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),(R Z5404 u22 22),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2551 49),Z6500,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3432,(R Z7202 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1831 36),Z5752,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2806,(R Z6700 u110 110),Z2806,Z2806⟩,⟨Z3670,Z7356,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,Z7422,(R u1 Z15 1)⟩,⟨Z948,(R Z5055 u76 76),Z948,Z948⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5851,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u52 Z2878 52),(R Z6759 u44 44),(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4120 u76 76),Z7589,(R u65 Z225 65)⟩,⟨Z1136,Z5192,Z1136,Z1136⟩,⟨(R Z2184 u110 110),Z6118,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u52 Z3082 52),Z6906,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨Z460,Z4326,(R (R Z7833 u44 44) u110 110),Z460⟩,⟨(R u92 Z1369 92),(R Z5320 u22 22),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2475 u44 44),Z6292,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3258 127),(R Z7103 u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z720 u110 110),Z4716,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5485,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6562,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3500,Z7246,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R Z7472 u104 104),Z35⟩,⟨(R u52 Z980 52),(R Z5080 u22 22),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z2035 36),Z5918,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2940 113),(R (R Z6802 u88 88) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4172,(R Z7698 u104 104),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1191,Z5215,Z1191,Z1191⟩,⟨Z2236,Z6162,Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R Z6994 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4450,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1456,(R Z5355 u22 22),Z1456,Z1456⟩,⟨(R u49 Z2519 49),(R Z6364 u88 88),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3291 127),(R Z7141 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4920 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5643,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z6608,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,(R Z7276 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R (R Z7518 u88 88) u110 110),(R u65 Z67 65)⟩,⟨Z1052,Z5123,Z1052,Z1052⟩,⟨Z2119,(R Z6004 u104 104),Z2119,Z2119⟩,⟨(R Z2990 u26 26),(R Z6834 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4246,(R Z7734 u104 104),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1267 90),Z5257,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2300,Z6202,Z2300,Z2300⟩,⟨Z3197,Z7052,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4524,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5392 u22 22),Z1503,Z1503⟩,⟨(R u113 Z2539 113),Z6410,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R Z7174 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4947 u22 22) u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),Z5731,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2788,(R Z6658 u110 110),Z2788,Z2788⟩,⟨Z3620,(R Z7319 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R (R Z7541 u44 44) u88 88),(R u65 Z128 65)⟩,⟨Z1110,Z5169,Z1110,Z1110⟩,⟨Z2153,Z6066,Z2153,Z2153⟩,⟨Z3012,(R Z6868 u104 104),Z3012,Z3012⟩⟩,⟨⟨Z406,(R Z4296 u22 22),(R (R Z7778 u104 104) u110 110),Z406⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5297,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2358,Z6250,Z2358,Z2358⟩,⟨(R Z3229 u110 110),(R Z7082 u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z681,Z4654,Z681,Z681⟩,⟨Z1536,(R Z5409 u22 22),Z1536,Z1536⟩,⟨(R u113 Z2575 113),(R Z6516 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3446,(R Z7207 u88 88),Z3446,Z3446⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5004 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z6720,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3686,(R (R Z7378 u44 44) u104 104),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,Z7443,(R u65 Z21 65)⟩,⟨Z961,Z5062,Z961,Z961⟩,⟨Z1978,Z5863,Z1978,Z1978⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6765 u88 88),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z237 65),Z4130,Z7611,(R u65 Z237 65)⟩,⟨Z1153,(R Z5197 u22 22),Z1153,Z1153⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u92 Z3110 92),(R Z6948 u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R Z483 u26 26),Z4346,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5325 u22 22),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2479 u44 44),Z6314,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3263 127),(R Z7121 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4724,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5503,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6570,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3521,Z7251,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R (R Z7494 u88 88) u104 104),(R u1 Z39 1)⟩,⟨(R u52 Z989 52),(R Z5084 u22 22),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z2054 u8 8) u38 38),Z5960,(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨(R u113 Z2952 113),Z6808,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4184,(R Z7708 u110 110),(R u72 Z285 72)⟩,⟨(R (R Z1205 u8 8) u22 22),Z5236,(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨Z2241,Z6170,Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z7016 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5361 u22 22),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7151,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4929 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5659,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6630 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3578,(R Z7288 u110 110),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R (R Z7524 u88 88) u104 104),(R u65 Z71 65)⟩,⟨Z1059,Z5134,Z1059,Z1059⟩,⟨Z2130,(R Z6016 u110 110),Z2130,Z2130⟩,⟨Z2997,Z6839,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z341 79),(R Z4256 u22 22),Z7747,(R u79 Z341 79)⟩,⟨Z1280,Z5264,Z1280,Z1280⟩,⟨Z2338,Z6212,Z2338,Z2338⟩,⟨Z3202,Z7058,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z645 79),Z4538,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5396 u22 22),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z6420,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3376,(R Z7183 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4951 u22 22) u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z5736,Z1817,Z1817⟩,⟨(R u102 Z2793 102),(R (R Z6674 u44 44) u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3639,Z7343,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z141,(R Z4062 u76 76),(R (R (R Z7548 u88 88) u104 104) u110 110),Z141⟩,⟨Z1120,Z5175,Z1120,Z1120⟩,⟨(R Z2162 u44 44),(R Z6082 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3036 63),Z6883,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4300 u22 22),(R (R Z7799 u104 104) u110 110),(R u1 Z426 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5304,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2367,Z6260,Z2367,Z2367⟩,⟨(R u63 Z3238 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,Z4688,Z690,Z690⟩,⟨Z1540,(R Z5414 u22 22),Z1540,Z1540⟩,⟨Z2594,Z6532,Z2594,Z2594⟩,⟨Z3458,(R (R Z7211 u88 88) u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z904 90),(R Z5010 u76 76),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1900 102),Z5833,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2841 127),(R Z6734 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7387,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7461 u104 104),(R u65 Z25 65)⟩,⟨Z967,Z5069,Z967,Z967⟩,⟨Z2001,Z5868,Z2001,Z2001⟩,⟨Z2912,(R Z6786 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z247,Z4144,(R Z7616 u104 104),Z247⟩,⟨Z1171,(R Z5203 u22 22),Z1171,Z1171⟩,⟨(R Z2212 u44 44),Z6140,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R (R Z6954 u44 44) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z495 90),Z4358,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1427 92),(R Z5344 u22 22),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2505 u104 104),(R Z6330 u44 44),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3267 63),Z7126,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4732,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1629 u28 28),Z5602,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u52 Z2669 52),Z6580,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3536,Z7256,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R Z7499 u88 88),(R u1 Z43 1)⟩,⟨(R u92 Z1010 92),Z5090,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2107,Z5968,Z2107,Z2107⟩,⟨(R u113 Z2958 113),(R Z6814 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R Z4192 u22 22),(R Z7716 u104 104),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1248,Z5246,Z1248,Z1248⟩,⟨Z2280,(R Z6180 u88 88),Z2280,Z2280⟩,⟨Z3177,(R Z7021 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z5367 u22 22),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R Z6382 u44 44) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3300 127),(R Z7157 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R Z4936 u76 76),Z758,Z758⟩,⟨(R Z1737 u38 38),Z5690,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6638 u104 104) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3602,Z7296,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7530 u88 88),(R u1 Z102 1)⟩,⟨Z1070,Z5141,Z1070,Z1070⟩,⟨Z2135,Z6036,Z2135,Z2135⟩,⟨Z3003,Z6846,Z3003,Z3003⟩⟩,⟨⟨(R u72 Z380 72),(R Z4268 u22 22),(R Z7752 u104 104),(R u72 Z380 72)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z5286,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z2344 u110 110),(R Z6220 u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3214,Z7067,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z656 79),Z4546,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1528,(R Z5400 u22 22),Z1528,Z1528⟩,⟨(R u49 Z2547 49),(R Z6434 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4964 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5748,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨Z2797,(R Z6686 u44 44),Z2797,Z2797⟩,⟨Z3661,(R Z7349 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4094 u76 76),(R Z7556 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1124 u88 88),Z5184,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2170,Z6100,Z2170,Z2170⟩,⟨(R u127 Z3050 127),Z6891,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u22 22),(R Z7821 u104 104),(R u65 Z441 65)⟩,⟨(R u90 Z1334 90),Z5309,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6270,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7093 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4696,Z694,Z694⟩,⟨(R u90 Z1544 90),Z5436,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6540,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3467,(R Z7220 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z5039 u76 76),Z917,Z917⟩,⟨Z1923,Z5837,Z1923,Z1923⟩,⟨(R u127 Z2850 127),(R Z6741 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3716,(R Z7401 u88 88),Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32312 ok32312)
