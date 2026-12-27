import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s29726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549404860440) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 136350985551916) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970471896088716) (lf 8117459179931387346952) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 129756868477008) (lf 2007157) (lf 2007157))) (node (node (lf 10403029131) (lf 1135023667417153620) (lf 10403029131) (lf 10403029131)) (node (lf 129753983303820) (lf 138555109113976) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237781) (lf 1098959680723877908) (lf 121510599237781) (lf 121510599237781)) (lf 2072701)) (node (node (lf 1812111379) (lf 9297996761853464100880) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 14093639762) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1135028616763703452) (lf 129754318340146) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3375377)) (node (node (lf 85835946946058649289785356) (lf 100066027552796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17181409464) (lf 945866978798223434) (lf 17181409464) (lf 17181409464)) (node (lf 15772246187) (lf 9002812842170206535722) (lf 15772246187) (lf 15772246187)) (lf 3227987))) (node (node (node (lf 1597579) (lf 1116982328255512604) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 119858445107246) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 9395634188) (lf 5436465169) (lf 5436465169)) (lf 1117027414004498644)) (node (node (lf 95117487743115) (lf 1135043458626453624) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941189365801) (lf 122604673957896) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311441748167) (lf 81370840432660) (lf 119311441748167) (lf 119311441748167)) (lf 141304224719037)) (node (node (lf 1677893637) (lf 756690501989793816) (lf 1677893637) (lf 1677893637)) (node (lf 16711622825) (lf 93465468461098) (lf 16711622825) (lf 16711622825)) (node (lf 1925351) (lf 115461338054716) (lf 1925351) (lf 1925351)) (lf 3522845)) (node (node (lf 121506572181645) (lf 138548935098396) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 14496366687) (lf 1630279) (lf 1630279)) (node (lf 139104396091565) (lf 118760543928368) (lf 139104396091565) (lf 139104396091565)) (lf 3178861))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 32438747504683) (lf 113262180548666) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 990868890009862156) (lf 120410819158163) (lf 120410819158163)) (lf 9150697582724241866934)) (node (node (lf 5301739535) (lf 7822122127965194256400) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 118756651819020) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006221012) (lf 11408900138) (lf 136354006221012) (lf 136354006221012)) (lf 1056879)) (node (node (lf 14429642899) (lf 963864884028997656) (lf 14429642899) (lf 14429642899)) (node (lf 846779546229620890) (lf 1098976173398679602) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 7315693637) (lf 129755660517446) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 188431) (lf 9297942731852075089960) (lf 188431) (lf 188431)) (node (lf 7047094341) (lf 9127198728) (lf 7047094341) (lf 7047094341)) (node (lf 16040911055) (lf 882806687403638840) (lf 16040911055) (lf 16040911055)) (lf 3219847))) (node (node (node (lf 2751602697) (lf 12483584058) (lf 2751602697) (lf 2751602697)) (node (lf 33538393350187) (lf 8855401042256591503444) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045637) (lf 9932767252) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284664)) (node (node (lf 26939175854089) (lf 7600833256674315042832) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852236821) (lf 1098959680724262932) (lf 7852236821) (lf 7852236821)) (node (lf 68725718605909) (lf 13288128560) (lf 68725718605909) (lf 68725718605909)) (lf 1153058960071049438)) (node (node (lf 85232590957988797898440714) (lf 16107044888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12685107357) (lf 118760409915460) (lf 12685107357) (lf 12685107357)) (node (lf 8121098345) (lf 15839461484) (lf 8121098345) (lf 8121098345)) (lf 3227973)) (node (node (lf 2214830097) (lf 8855220876281263800364) (lf 2214830097) (lf 2214830097)) (node (lf 129207314800843) (lf 891787497708060680) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175186156) (lf 1098986069003206724) (lf 16175186156) (lf 16175186156)) (lf 1080953530431176720)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 9298276000423524368428) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 990866690986868744) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389566549) (lf 1098997070428012626) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624270987) (lf 1135024766928781398) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 1004384089891045384) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206597) (lf 828743702276407316) (lf 134705007206597) (lf 134705007206597)) (lf 114852675792889672658419772)) (node (node (lf 10403094675) (lf 9150539902853831098384) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 14764728412) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 111063023042616) (lf 778319) (lf 778319)) (lf 3522833)) (node (node (lf 85837127663781805736230924) (lf 9297996768450533867548) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 990902975072010314) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 118759604289584) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473751))) (node (node (node (lf 1089541) (lf 819747502097350696) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 9150666020136072118318) (lf 57728186064937) (lf 57728186064937)) (node (lf 1728595) (lf 107761535320076) (lf 1728595) (lf 1728595)) (lf 8121147479)) (node (node (lf 86321394720901) (lf 783705503086870544) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688745) (lf 122610043125768) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441649815) (lf 118757188763668) (lf 119311441649815) (lf 119311441649815)) (lf 139104664527069)) (node (node (lf 117108525670533) (lf 1116978477548142616) (lf 117108525670533) (lf 117108525670533)) (node (lf 67623924883483) (lf 122608834625584) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 129754989428796) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 8117288054694580748428) (lf 6420241649148895789096) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127007486173319) (lf 1062970465587028060) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980484269) (lf 120952453726256) (lf 16980484269) (lf 16980484269)) (lf 3441009))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 96218878664843) (lf 131953878499386) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605092909203) (lf 8117450174931155845132) (lf 133605092909203) (lf 133605092909203)) (lf 13872528070710259515448)) (node (node (lf 9731956875) (lf 6346436645261274316816) (lf 9731956875) (lf 9731956875)) (node (lf 1089971177395601554) (lf 14966489108) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 107763548586026) (lf 51133398278219) (lf 51133398278219)) (lf 974943)) (node (node (lf 963870385950048390) (lf 1135001672419213336) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 1004411580903374904) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443547845) (lf 129755928952906) (lf 16443547845) (lf 16443547845)) (lf 3408183)) (node (node (lf 1319063) (lf 102265856147496) (lf 1319063) (lf 1319063)) (node (lf 1477237857751449608) (lf 107761266884616) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 1974385) (lf 891813888269008952) (lf 1974385) (lf 1974385)) (lf 3441021))) (node (node (node (lf 756683911430455428) (lf 1116999922454822970) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723179) (lf 138552693194836) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510599237843) (lf 9932963860) (lf 121510599237843) (lf 121510599237843)) (lf 8389615707)) (node (node (lf 44533509398537) (lf 9297933711458680799248) (lf 44533509398537) (lf 44533509398537)) (node (lf 1387172460931514388) (lf 14966734898) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 1567320846287716436) (lf 1769520) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8658034801)) (node (node (lf 14698127515) (lf 1135043453861691416) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 1062957271447494724) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 134155183489116) (lf 1925227) (lf 1925227)) (lf 3424585)) (node (node (lf 1319057) (lf 9297978762848117375020) (lf 1319057) (lf 1319057)) (node (lf 13624713357) (lf 74773770403848) (lf 13624713357) (lf 13624713357)) (node (lf 1990771) (lf 1098986069003403332) (lf 1990771) (lf 1990771)) (lf 107213926793240)))) (node (node (node (node (lf 1335429) (lf 837759151358033948) (lf 1335429) (lf 1335429)) (node (lf 8486322024707362447522) (lf 102266258800686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 118756383457288) (lf 113813078204559) (lf 113813078204559)) (lf 139104664576213)) (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 122604673695752) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 7305793440084505690132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245805)) (node (node (lf 14161207443) (lf 119856431841296) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 15838576735) (lf 66524279136281) (lf 66524279136281)) (node (lf 876645) (lf 120958627840056) (lf 876645) (lf 876645)) (lf 3473689)) (node (node (lf 103914386186381) (lf 9150539909450900865052) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 129757338239056) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314358828) (lf 1098981670956531760) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195229))) (node (node (node (lf 4630683653) (lf 1080956280485314600) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 113261912113206) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020456222141603906) (lf 115458116829196) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130791)) (node (node (lf 10537279629) (lf 9663873040) (lf 10537279629) (lf 10537279629)) (node (lf 62125695672337) (lf 1062972116733624328) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 11140464678) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513900345131228)) (node (node (lf 116558232961156) (lf 981877083783626776) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 14967046192) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 14497120324) (lf 1990819) (lf 1990819)) (lf 3522857)) (node (node (lf 8117414157133615890572) (lf 94569274638376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1035945575395639430) (lf 8117197971152999383048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 1098993765584617520) (lf 7584210991) (lf 7584210991)) (lf 3277173))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 116562057658446) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 93468420816916) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554777)) (node (node (lf 11745222795) (lf 7822176171160722800656) (lf 11745222795) (lf 11745222795)) (node (lf 3825623061) (lf 909808494965243924) (lf 3825623061) (lf 3825623061)) (node (lf 138003542139083) (lf 120957688315946) (lf 138003542139083) (lf 138003542139083)) (lf 2105583)) (node (node (lf 10330428900450345598996) (lf 12214255640) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8389107771) (lf 1062952873400983612) (lf 8389107771) (lf 8389107771)) (node (lf 7986798631) (lf 14764703824) (lf 7986798631) (lf 7986798631)) (lf 3359035)) (node (node (lf 1269903) (lf 119858042454056) (lf 1269903) (lf 1269903)) (node (lf 12175328513094792527882) (lf 14496628744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129454063665) (lf 118759604682808) (lf 62129454063665) (lf 62129454063665)) (lf 3383707))) (node (node (node (lf 92368641532038) (lf 13826023502) (lf 92368641532038) (lf 92368641532038)) (node (lf 59926672416781) (lf 131955757547606) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510330785989) (lf 6789167512429386874900) (lf 121510330785989) (lf 121510330785989)) (lf 16980599019)) (node (node (lf 79724190736521) (lf 8855220860888101011472) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407757334) (lf 13154115652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 16375513136) (lf 139103053766869) (lf 139103053766869)) (lf 17249018097)) (node (node (lf 14698111115) (lf 92369446043676) (lf 14698111115) (lf 14698111115)) (node (lf 1135011022429847708) (lf 122608834707526) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16040960235) (lf 891803990382477350) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 1368227) (lf 113261241024556) (lf 1368227) (lf 1368227)) (node (lf 15906611397) (lf 828737105206640648) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 118760544206918) (lf 16577896691) (lf 16577896691)) (lf 107214866432024)))) (node (node (node (node (lf 1335431) (lf 10940022812) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 113261375242286) (lf 1384489) (lf 1384489)) (node (lf 1071978770998050958) (lf 81373255860236) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139104664461525)) (node (node (lf 9887652990688889487364) (lf 16912769148) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130853629149350) (lf 882780300131205128) (lf 130853629149350) (lf 130853629149350)) (node (lf 9003002017000365523092) (lf 9002920916466635718676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 138548129792016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1004410480183771174) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 107764756545596) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 121506840682645) (lf 9150566931048665137180) (lf 121506840682645) (lf 121506840682645)) (node (lf 11953940565910645915652) (lf 115455701016658) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 990899676335603760) (lf 15906726061) (lf 15906726061)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513416) (lf 131953610063926) (lf 101166412513416) (lf 101166412513416)) (node (lf 120410953392339) (lf 129751768203276) (lf 120410953392339) (lf 120410953392339)) (lf 16577880247)) (node (node (lf 11611119757) (lf 6198808649475800924176) (lf 11611119757) (lf 11611119757)) (node (lf 3959873587) (lf 846753702135431180) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061472918) (lf 11140726822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9335178535360133824700)) (node (node (lf 3691192343) (lf 783720896249823256) (lf 3691192343) (lf 3691192343)) (node (lf 138001394393259) (lf 882803389875388466) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 13288210502) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 778273) (lf 6715398561528040243240) (lf 778273) (lf 778273)) (node (lf 4765294601) (lf 7305577260705321746440) (lf 4765294601) (lf 4765294601)) (node (lf 16175194319) (lf 134154915053616) (lf 16175194319) (lf 16175194319)) (lf 3424633))) (node (node (node (lf 13745036271623) (lf 1135007172595253302) (lf 13745036271623) (lf 13745036271623)) (node (lf 8633859947400709554314) (lf 136353267253326) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 103364025614356) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283577)) (node (node (lf 13892968591) (lf 9297915697060171284496) (lf 13892968591) (lf 13892968591)) (node (lf 7852154901) (lf 122610043224084) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675162) (lf 11945787440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056415)) (node (node (lf 1269787) (lf 13825064984) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1004413780731969604) (lf 8389107757) (lf 8389107757)) (node (lf 16577781959) (lf 14093713490) (lf 16577781959) (lf 16577781959)) (lf 3522875)) (node (node (lf 1826959) (lf 138549740404776) (lf 1826959) (lf 1826959)) (node (lf 15772278987) (lf 134149546344456) (lf 15772278987) (lf 15772278987)) (node (lf 111225898279995991730552880) (lf 9002902928456405270596) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734172510832263184))) (node (node (node (lf 5033271307) (lf 981901280086278228) (lf 5033271307) (lf 5033271307)) (node (lf 130303739125901) (lf 136354072559706) (lf 130303739125901) (lf 130303739125901)) (node (lf 117112149942421) (lf 882786895388868628) (lf 117112149942421) (lf 117112149942421)) (lf 16846315707)) (node (node (lf 87970662170764) (lf 8855256889685120040976) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107859607) (lf 13556768842) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 108863597101106) (lf 139103053766813) (lf 139103053766813)) (lf 3227907)) (node (node (lf 33537051025421) (lf 8855211860285916020764) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685090977) (lf 122610043633734) (lf 12685090977) (lf 12685090977)) (node (lf 16040943819) (lf 801734195516145706) (lf 16040943819) (lf 16040943819)) (lf 3457359)) (node (node (lf 30239724216359) (lf 9298113870836938735660) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 972885280778911752) (lf 129757137682628) (lf 129757137682628)) (node (lf 16577880243) (lf 990907372917112912) (lf 16577880243) (lf 16577880243)) (lf 1597464))))) (node (node (node (node (node (lf 286725) (lf 138551552344088) (lf 286725) (lf 286725)) (node (lf 96218610196615) (lf 138550008840236) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137633420) (lf 891787499989942280) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727597867093) (lf 134154915053648) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476770955) (lf 14362632278) (lf 11476770955) (lf 11476770955)) (node (lf 129754989961356) (lf 9298276037806919712880) (lf 129754989961356) (lf 129754989961356)) (node (lf 134704738771141) (lf 7305712375291212873748) (lf 134704738771141) (lf 134704738771141)) (lf 68727329366109)) (node (node (lf 5570207763) (lf 113259361976336) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685277846) (lf 14966997074) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1826911) (lf 134152364916786) (lf 1826911) (lf 1826911)) (lf 3440913)) (node (node (lf 85837127663781805736280084) (lf 9297978754052024352796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750106329248) (lf 1004418179181199434) (lf 140750106329248) (lf 140750106329248)) (node (lf 9224444023324234301610) (lf 93465468338218) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139))) (node (node (node (lf 1335443) (lf 1116999920441557020) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 131953073193006) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843434513) (lf 97865930522636) (lf 62127843434513) (lf 62127843434513)) (lf 1135041812513980628)) (node (node (lf 9731940491) (lf 702640708586242064) (lf 9731940491) (lf 9731940491)) (node (lf 26941189365777) (lf 945830694914506760) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415315) (lf 1062930883168305172) (lf 135804250415315) (lf 135804250415315)) (lf 141304224653533)) (node (node (lf 5704458261) (lf 774704900767711256) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475176) (lf 103360468844592) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990887) (lf 14497054780) (lf 1990887) (lf 1990887)) (lf 3359007)) (node (node (lf 121508719730837) (lf 9150666010240467468316) (lf 121508719730837) (lf 121508719730837)) (node (lf 5839118407) (lf 14967046248) (lf 5839118407) (lf 5839118407)) (node (lf 16175177901) (lf 108858631045168) (lf 16175177901) (lf 16175177901)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 1080958479508570156) (lf 4765048839) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 116560715481146) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133604958691475) (lf 846753701128798220) (lf 133604958691475) (lf 133604958691475)) (lf 2039929)) (node (node (lf 5301723147) (lf 85771570872336) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 990868890211549196) (lf 133603213598867) (lf 133603213598867)) (node (lf 16644776150) (lf 97867943788586) (lf 16644776150) (lf 16644776150)) (lf 1056863)) (node (node (lf 12282159239) (lf 11543085080) (lf 12282159239) (lf 12282159239)) (node (lf 1126003273486450858) (lf 882806688410271800) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7852564549) (lf 134153707094086) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 778263) (lf 100066832859176) (lf 778263) (lf 778263)) (node (lf 5436383241) (lf 97865662087176) (lf 5436383241) (lf 5436383241)) (node (lf 16040911023) (lf 972885284000137272) (lf 16040911023) (lf 16040911023)) (lf 3375485))) (node (node (node (lf 2751668233) (lf 13087752250) (lf 2751668233) (lf 2751668233)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995510293) (lf 115458653700116) (lf 51132995510293) (lf 51132995510293)) (lf 1121531563521802424)) (node (node (lf 26939175837705) (lf 94567664025616) (lf 26939175837705) (lf 26939175837705)) (node (lf 1387141674337452052) (lf 14966636582) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 51133398294557) (lf 13556596784) (lf 51133398294557) (lf 51133398294557)) (lf 2105473)) (node (node (lf 10537361555) (lf 16643981336) (lf 10537361555) (lf 10537361555)) (node (lf 16980091067) (lf 122610043617348) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 16376332404) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 2214797329) (lf 9150368781461153497132) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 74772159791112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541484) (lf 972892981386952772) (lf 140753663541484) (lf 140753663541484)) (lf 1116982327450206224)))) (node (node (node (node (lf 1106053) (lf 878297595318222876) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 100067235512366) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 74773770665992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676557187077582389332) (lf 129756868477032) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 9127583752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510330671253) (lf 8707691946493453205524) (lf 121510330671253) (lf 121510330671253)) (lf 114852675792889672658288700)) (node (node (lf 12013707411) (lf 9298113855443775946768) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 14967079004) (lf 3825655849) (lf 3825655849)) (node (lf 1827035) (lf 12348686392) (lf 1827035) (lf 1827035)) (lf 3375385)) (node (node (lf 86322065875085) (lf 113260167282716) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 111057654505546) (lf 614467) (lf 614467)) (node (lf 13429734148749317144620) (lf 101162049536048) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3490135))) (node (node (node (lf 872488965) (lf 837761900606865448) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 9298239972726016966702) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033618231379) (lf 108861046964236) (lf 50033618231379) (lf 50033618231379)) (lf 8121147447)) (node (node (lf 95117487743109) (lf 819734300642705424) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695688721) (lf 990866691188293640) (lf 62125695688721) (lf 62125695688721)) (node (lf 135804250415255) (lf 1098997066267262996) (lf 135804250415255) (lf 135804250415255)) (lf 139104664527037)) (node (node (lf 85771907383428) (lf 774711497837576216) (lf 85771907383428) (lf 85771907383428)) (node (lf 94902964506261946789871642) (lf 122609103093808) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 134153036005436) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 6715389554328785485864) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442498) (lf 129749620686943) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9298240007368016167084) (lf 6979977264) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (node (lf 129204361732267) (lf 136351925076026) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043744303020015894674) (lf 118756651696140) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872496543863466164280)) (node (node (lf 9731956871) (lf 6420223621556246741008) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376418857106) (lf 828743701672427540) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733439179) (lf 108863060230186) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 31337759285257) (lf 11677319192) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 122610043519032) (lf 1548349) (lf 1548349)) (node (lf 134156258156740) (lf 134153975529546) (lf 134156258156740) (lf 134156258156740)) (lf 3424567)) (node (node (lf 1319055) (lf 113260972589096) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 108860778528776) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 118759604486200) (lf 62129722695761) (lf 62129722695761)) (lf 3506557))) (node (node (node (lf 79174032212100) (lf 1135009371618508858) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964941) (lf 9150666041026793046100) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311307530437) (lf 129752305074196) (lf 119311307530437) (lf 119311307530437)) (lf 8389615675)) (node (node (lf 82209907356971112272592904) (lf 6715398548333900709904) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 14966784056) (lf 31339772796967) (lf 31339772796967)) (node (lf 1567303803656110108) (lf 14764703792) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 17249050873)) (node (node (lf 12550627475) (lf 6346436651858344083484) (lf 12550627475) (lf 12550627475)) (node (lf 12684992669) (lf 1062972120760156228) (lf 12684992669) (lf 12684992669)) (node (lf 7315742795) (lf 15838576744) (lf 7315742795) (lf 7315742795)) (lf 3490121)) (node (node (lf 319523) (lf 102266124582956) (lf 319523) (lf 319523)) (node (lf 15906611403) (lf 7231952413996934955016) (lf 15906611403) (lf 15906611403)) (node (lf 7852679251) (lf 118760544010310) (lf 7852679251) (lf 7852679251)) (lf 100066497314840)))) (node (node (node (node (lf 1597573) (lf 878304192388087836) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 8855274920576303972398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532684431) (lf 990866691792273416) (lf 131405532684431) (lf 131405532684431)) (lf 139104933028069)) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (node (lf 131403384971407) (lf 1004400582565707784) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117540287063797563540) (lf 972885281584218132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139105067245789)) (node (node (lf 12013756563) (lf 8855419019271705673744) (lf 12013756563) (lf 12013756563)) (node (lf 3825541145) (lf 15839518828) (lf 3825541145) (lf 3825541145)) (node (lf 942187) (lf 12348883000) (lf 942187) (lf 942187)) (lf 3490073)) (node (node (lf 121508719730843) (lf 117658213859356) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 118761349439570) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 891820483057057840) (lf 16175177963) (lf 16175177963)) (lf 3244381))) (node (node (node (lf 9463472261) (lf 819749701120606252) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 116560447045686) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438002440724053245970) (lf 14496661516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130775)) (node (node (lf 11611021453) (lf 1080943082922508304) (lf 11611021453) (lf 11611021453)) (node (lf 62125695639569) (lf 666609717040283660) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 101166210285606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445872513900345131196)) (node (node (lf 954848892909928580) (lf 11274616856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 6980100144) (lf 103916399648923) (lf 103916399648923)) (node (lf 1597603) (lf 13154189380) (lf 1597603) (lf 1597603)) (lf 3162411)) (node (node (lf 270363) (lf 8855211866882985787432) (lf 270363) (lf 270363)) (node (lf 8486466157489704943750) (lf 81372987424776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449731119) (lf 120960775323696) (lf 7449731119) (lf 7449731119)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 13087719478) (lf 13355901063) (lf 13355901063)) (node (lf 129205167055019) (lf 117661569302606) (lf 129205167055019) (lf 129205167055019)) (node (lf 1744981) (lf 9932505108) (lf 1744981) (lf 1744981)) (lf 136905775554745)) (node (node (lf 13892706443) (lf 92368640737296) (lf 13892706443) (lf 13892706443)) (node (lf 7852204083) (lf 122605479264276) (lf 7852204083) (lf 7852204083)) (node (lf 120410684874907) (lf 11409358890) (lf 120410684874907) (lf 120410684874907)) (lf 2105567)) (node (node (lf 10330428896601853558792) (lf 1080963973643681816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 891820484734795844) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 852048) (lf 6912794663) (lf 6912794663)) (lf 3391803)) (node (node (lf 1826971) (lf 8855419032465845207080) (lf 1826971) (lf 1826971)) (node (lf 12175328519691862294538) (lf 120955406614536) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991999184976) (lf 891820483728162884) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3408255))) (node (node (node (lf 92368641532036) (lf 1117005970372755534) (lf 92368641532036) (lf 92368641532036)) (node (lf 59927477723149) (lf 136353804124246) (lf 59927477723149) (lf 59927477723149)) (node (lf 134705007206611) (lf 6936741465019331723284) (lf 134705007206611) (lf 134705007206611)) (lf 16980599003)) (node (node (lf 88520417976457) (lf 9150368766067990708240) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 14966882372) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 101167015591986) (lf 121510733455517) (lf 121510733455517)) (lf 2105593)) (node (node (lf 14698373275) (lf 8855193845887406506012) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 945864779774967878) (lf 516155) (lf 516155)) (node (lf 16846266603) (lf 1098969576328527910) (lf 16846266603) (lf 16846266603)) (lf 3359055)) (node (node (lf 1400995) (lf 116559775957036) (lf 1400995) (lf 1400995)) (node (lf 14832672909) (lf 8707691939896383438856) (lf 14832672909) (lf 14832672909)) (node (lf 16846332147) (lf 1062968272603676742) (lf 16846332147) (lf 16846332147)) (lf 117658683621400)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 116559910174766) (lf 31339370061863) (lf 31339370061863)) (node (lf 1071978770998018190) (lf 6936642381429482881036) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9298276040563618513108)) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130853629149326) (lf 891787499385962504) (lf 130853629149326) (lf 130853629149326)) (node (lf 9003002018649834291348) (lf 945837291111841812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 139105067049149)) (node (node (lf 1220629) (lf 9150666003643397701648) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 882798991828877354) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 108864268189756) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 103914654638221) (lf 9298140883638609985564) (lf 103914654638221) (lf 103914654638221)) (node (lf 15369674949) (lf 1062964968028889170) (lf 15369674949) (lf 15369674949)) (node (lf 16175177957) (lf 107759119401008) (lf 16175177957) (lf 16175177957)) (lf 3162467))) (node (node (node (lf 13221601413) (lf 11543085091) (lf 13221601413) (lf 13221601413)) (node (lf 101166412513416) (lf 136351656640566) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092925651) (lf 134149814779916) (lf 133605092925651) (lf 133605092925651)) (lf 16577781975)) (node (node (lf 6346382602072256233604) (lf 6346382602065745772560) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3691405331) (lf 882782499154460684) (lf 3691405331) (lf 3691405331)) (node (lf 9076798001593970114710) (lf 14496874534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872510601273245884)) (node (node (lf 5838675991) (lf 819749693805658136) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393243) (lf 118759201955890) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 14497136710) (lf 7852597349) (lf 7852597349)) (lf 3178801)) (node (node (lf 221207) (lf 95668786282536) (lf 221207) (lf 221207)) (node (lf 7047094343) (lf 666607518621007880) (lf 7047094343) (lf 7047094343)) (node (lf 16175194287) (lf 120953259130928) (lf 16175194287) (lf 16175194287)) (lf 3449251))) (node (node (node (lf 1677795333) (lf 1135014320695902262) (lf 1677795333) (lf 1677795333)) (node (lf 8633913990596238000266) (lf 138552290541646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135158341) (lf 107762072190996) (lf 64327135158341) (lf 64327135158341)) (lf 136905641107641)) (node (node (lf 7600842263877932630150) (lf 6420241635954756255760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107669) (lf 81370840555540) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029609626) (lf 12348489776) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023663)) (node (node (lf 3959660571) (lf 14227767320) (lf 3959660571) (lf 3959660571)) (node (lf 8389107741) (lf 122608700489796) (lf 8389107741) (lf 8389107741)) (node (lf 16577781927) (lf 134154512400466) (lf 16577781927) (lf 16577781927)) (lf 3350935)) (node (node (lf 999887088542466190) (lf 9150666016837537234984) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893197963) (lf 801715503818473480) (lf 13893197963) (lf 13893197963)) (node (lf 111225898279994892218925104) (lf 118760409792580) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 837759150552727568))) (node (node (node (lf 5033385995) (lf 14228414548) (lf 5033385995) (lf 5033385995)) (node (lf 130304812884109) (lf 138553095848026) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704470319253) (lf 81369229557780) (lf 134704470319253) (lf 134704470319253)) (lf 16846250203)) (node (node (lf 87970662170760) (lf 9150404794865009737744) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669479) (lf 14966931530) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353237) (lf 11946033202) (lf 16980353237) (lf 16980353237)) (lf 3285391)) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248526521) (lf 990900776048754758) (lf 17248526521) (lf 17248526521)) (node (lf 16040943787) (lf 118758664699946) (lf 16040943787) (lf 16040943787)) (lf 3490127)) (node (node (lf 88859811120685952419553314) (lf 117659287601196) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120959836651660) (lf 882780300735184904) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315699) (lf 1098993765584617552) (lf 16846315699) (lf 16846315699)) (lf 131952334995480))))) (node (node (node (node (node (lf 548869) (lf 774708756574732316) (lf 548869) (lf 548869)) (node (lf 127005338443943) (lf 9150666019036560490540) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 9002902895471056437256) (lf 1695823) (lf 1695823)) (node (lf 8389599349) (lf 1098999263142838352) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624254603) (lf 14362894422) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 630578720997998600) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 972875385979420692) (lf 119311307415701) (lf 119311307415701)) (lf 68727329366077)) (node (node (lf 5570453523) (lf 116557896908816) (lf 5570453523) (lf 5570453523)) (node (lf 1107986675685179542) (lf 1769567) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778331) (lf 103366441533496) (lf 778331) (lf 778331)) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 102265050841116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17181409440) (lf 118760812568650) (lf 17181409440) (lf 17181409440)) (node (lf 1941613) (lf 846774590507466800) (lf 1941613) (lf 1941613)) (lf 3359063))) (node (node (node (lf 1597587) (lf 1135014318951071772) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 136351119769646) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 101164465455116) (lf 7583965201) (lf 7583965201)) (lf 1135043461982748884)) (node (node (lf 10537246859) (lf 756683904919994384) (lf 10537246859) (lf 10537246859)) (node (lf 62125695688749) (lf 1004418174752014344) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1098959680724140052) (lf 119311441748119) (lf 119311441748119)) (lf 141304224653501)) (node (node (lf 5704491029) (lf 10469212184) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 122608163455024) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 120958896275516) (lf 1892547) (lf 1892547)) (lf 3408159)) (node (node (lf 121508719730829) (lf 9298239962830412316700) (lf 121508719730829) (lf 121508719730829)) (node (lf 127008023109831) (lf 129757339123820) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484325) (lf 1098989367538040880) (lf 16980484325) (lf 16980484325)) (lf 3342701))) (node (node (node (lf 9597689991) (lf 1116987276527599660) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 117660227125306) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 133605361377491) (lf 8707709956493916209164) (lf 133605361377491) (lf 133605361377491)) (lf 66528306077753)) (node (node (lf 5301723143) (lf 8855139796094808195088) (lf 5301723143) (lf 5301723143)) (node (lf 837769598262853778) (lf 76972794044428) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16644776148) (lf 101166478721066) (lf 16644776148) (lf 16644776148)) (lf 1007735)) (node (node (lf 14429642887) (lf 1080958476085461016) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450842) (lf 1004410481391730744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16443613413) (lf 13556645962) (lf 16443613413) (lf 16443613413)) (lf 3506485)) (node (node (lf 86441664369572614215221262) (lf 8855256902879259574312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7046995977) (lf 101164197019656) (lf 7046995977) (lf 7046995977)) (node (lf 16040714415) (lf 882806689014251576) (lf 16040714415) (lf 16040714415)) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 1080966176089964602) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926672416811) (lf 131955623329876) (lf 59926672416811) (lf 59926672416811)) (node (lf 64327672045589) (lf 14496727060) (lf 64327672045589) (lf 64327672045589)) (lf 1153058410315055288)) (node (node (lf 44531361882121) (lf 8855211853688846254096) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460931514418) (lf 11409285162) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 68725718605853) (lf 655408) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 10537361547) (lf 16912449560) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 990899676537126980) (lf 103916399599773) (lf 103916399599773)) (node (lf 7584161833) (lf 14764802140) (lf 7584161833) (lf 7584161833)) (lf 3293509)) (node (node (lf 10805813393) (lf 9297942734051098345516) (lf 10805813393) (lf 10805813393)) (node (lf 14832722117) (lf 118756382998536) (lf 14832722117) (lf 14832722117)) (node (lf 17181843694) (lf 118760409989188) (lf 17181843694) (lf 17181843694)) (lf 107212852920344)))) (node (node (node (node (lf 1138821) (lf 819744752848519196) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 8855256906177794457646) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 1062924286098538504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104933028083) (lf 134154915053672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 14631329882) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 14966390792) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206549) (lf 9002839851673342902292) (lf 134705007206549) (lf 134705007206549)) (lf 114852675792889672121417788)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 852063) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 115461069619256) (lf 1827031) (lf 1827031)) (lf 3408153)) (node (node (lf 103914386186389) (lf 116558702215196) (lf 103914386186389) (lf 103914386186389)) (node (lf 680003) (lf 122609640030288) (lf 680003) (lf 680003)) (node (lf 13429788193594314407980) (lf 103359462211632) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 11275624488) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 9298276001523035996206) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026200147) (lf 111060070252556) (lf 63228026200147) (lf 63228026200147)) (lf 7986667575)) (node (node (lf 9731940485) (lf 837748699420622864) (lf 9731940485) (lf 9731940485)) (node (lf 26941055115281) (lf 74773770788872) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804116164807) (lf 9003001981259928535060) (lf 135804116164807) (lf 135804116164807)) (lf 139104664395965)) (node (node (lf 954848892909928580) (lf 783718697226534936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665770) (lf 14965932080) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925283) (lf 108864805060676) (lf 1925283) (lf 1925283)) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 7600833269868454576168) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 963883583311200390) (lf 76974940848136) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 134148203872304) (lf 1957999) (lf 1957999)) (lf 3506545))) (node (node (node (lf 11208351879) (lf 878304194132918326) (lf 11208351879) (lf 11208351879)) (node (lf 102815948431499) (lf 138550948364346) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929188018558074372242) (lf 990868890010124300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13872528070710259417144)) (node (node (lf 11745239183) (lf 6715371526736136437776) (lf 11745239183) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 891794096455729172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 11409162282) (lf 138003542139091) (lf 138003542139091)) (lf 2105595)) (node (node (lf 84626873552489231146975240) (lf 1080959575597105176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4094124077) (lf 101162049855544) (lf 4094124077) (lf 4094124077)) (node (lf 7047274567) (lf 14093533264) (lf 7047274567) (lf 7047274567)) (lf 3506487)) (node (node (lf 1826977) (lf 116559507521576) (lf 1826977) (lf 1826977)) (node (lf 12175328519692063694914) (lf 9127460872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722695729) (lf 990893079265935416) (lf 62129722695729) (lf 62129722695729)) (lf 3539325))) (node (node (node (lf 756683911430455428) (lf 1135014320964337722) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 33538393350157) (lf 9298239993616737894484) (lf 33538393350157) (lf 33538393350157)) (node (lf 134704738771155) (lf 134150351650836) (lf 134704738771155) (lf 134704738771155)) (lf 8255135803)) (node (node (lf 82209907429036952849072140) (lf 6862972500923845558288) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 93694038668630720082395158) (lf 12617244732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12839492372788973043740) (lf 852016) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17249050865)) (node (node (lf 14698111123) (lf 6420223628153316507676) (lf 14698111123) (lf 14698111123)) (node (lf 16980091053) (lf 1099000917779185732) (lf 16980091053) (lf 16980091053)) (node (lf 7315742763) (lf 16375513192) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 352291) (lf 8855274919476792344620) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 828737103596027912) (lf 14832722061) (lf 14832722061)) (node (lf 7852679219) (lf 108858631127110) (lf 7852679219) (lf 7852679219)) (lf 107214597963800)))) (node (node (node (node (lf 1138823) (lf 954870333855924252) (lf 1138823) (lf 1138823)) (node (lf 8486322021408760414342) (lf 9150422825756193669166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998051014) (lf 1062924286098735112) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104933028053)) (node (node (lf 24740957921293) (lf 16644333688) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 1004403881100640264) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406036) (lf 882786897804951572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139105067245757)) (node (node (lf 14161240211) (lf 131951059927056) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 16375513183) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 129754720993336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841)) (node (node (lf 88521223348365) (lf 119857237147676) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 122610043732050) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 107757508788272) (lf 132507057873069) (lf 132507057873069)) (lf 3277149))) (node (node (node (lf 10000343173) (lf 837764099630121004) (lf 10000343173) (lf 10000343173)) (node (lf 12349415590) (lf 117659958689846) (lf 12349415590) (lf 12349415590)) (node (lf 102158438020455122562727954) (lf 120955675049996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130743)) (node (node (lf 10537246853) (lf 1116971880478343184) (lf 10537246853) (lf 10537246853)) (node (lf 11215841098488869093392) (lf 14966423564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191327264458147414166) (lf 103365233573926) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445872513900345000124)) (node (node (lf 116558702747780) (lf 1080956277062172696) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 129749620613168) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 129755526299716) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 270359) (lf 9150359772062875484200) (lf 270359) (lf 270359)) (node (lf 5436399685) (lf 666607514862911496) (lf 5436399685) (lf 5436399685)) (node (lf 16175194347) (lf 14496366640) (lf 16175194347) (lf 16175194347)) (lf 3375481))) (node (node (node (lf 13356032135) (lf 1080963977066709046) (lf 13356032135) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 119860592590926) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 97866467393556) (lf 51132995625029) (lf 51132995625029)) (lf 136905775325369)) (node (node (lf 11745222791) (lf 8855193839290336739344) (lf 11745222791) (lf 11745222791)) (node (lf 4094058517) (lf 945837291984273428) (lf 4094058517) (lf 4094058517)) (node (lf 9224371956933029675210) (lf 129753781469226) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056439)) (node (node (lf 10330428900450345598984) (lf 1116992771199516696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 1004411581708681284) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911047) (lf 15838576720) (lf 16040911047) (lf 16040911047)) (lf 3440955)) (node (node (lf 1237135) (lf 131952670539816) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385788735498) (lf 9127657480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 111225344864161882050265136) (lf 972886384317087812) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3441023))) (node (node (node (lf 1138699) (lf 1135020368882270286) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 138552827412566) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510330785941) (lf 972870987932844052) (lf 121510330785941) (lf 121510330785941)) (lf 16980598971)) (node (node (lf 720655664502898824) (lf 9297942718657935556624) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 13288333382) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 103366038880306) (lf 16980353243) (lf 16980353243)) (lf 2105585)) (node (node (lf 8043618171440365453450) (lf 7822194192156302082076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 1004418178912763974) (lf 516151) (lf 516151)) (node (lf 15906726091) (lf 6936777503711955402790) (lf 15906726091) (lf 15906726091)) (lf 3408207)) (node (node (lf 1466531) (lf 8855392013067104190508) (lf 1466531) (lf 1466531)) (node (lf 15906414733) (lf 7305793433487435923464) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 990900776652734534) (lf 16443662547) (lf 16443662547)) (lf 117660831105048)))) (node (node (node (node (lf 1204363) (lf 13087506460) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 9298113871936450363438) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092016033906830) (lf 91268860657676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135043461982863588)) (node (node (lf 9887652997286160605188) (lf 1117024659922944112) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 130853629116558) (lf 909801897895477256) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 118757188567060) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 1946361877) (lf 9298239956233342550032) (lf 1946361877) (lf 1946361877)) (node (lf 16711622839) (lf 118758665084970) (lf 16711622839) (lf 16711622839)) (node (lf 1876163) (lf 111063291478076) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 121508719763613) (lf 131951865233436) (lf 121508719763613) (lf 121508719763613)) (node (lf 14295801989) (lf 120960775348316) (lf 14295801989) (lf 14295801989)) (node (lf 132507057823917) (lf 1098986069003108400) (lf 132507057823917) (lf 132507057823917)) (lf 3228003))) (node (node (node (lf 13221666949) (lf 11544059948) (lf 13221666949) (lf 13221666949)) (node (lf 12349415560) (lf 138550679928886) (lf 12349415560) (lf 12349415560)) (node (lf 118211795902611) (lf 765688905688498188) (lf 118211795902611) (lf 118211795902611)) (lf 16577781943)) (node (node (lf 1171471) (lf 6420169578360718196752) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 909804096918732812) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043093) (lf 11140923430) (lf 136903762043093) (lf 136903762043093)) (lf 1056891)) (node (node (lf 5838921751) (lf 927836086473162776) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 122610043469874) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 120959567364166) (lf 7047258181) (lf 7047258181)) (lf 3244337)) (node (node (lf 221199) (lf 8855220874082240544808) (lf 221199) (lf 221199)) (node (lf 5436399625) (lf 91268592222216) (lf 5436399625) (lf 5436399625)) (node (lf 16040943823) (lf 1098999263142838320) (lf 16040943823) (lf 16040943823)) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 954870335869190202) (lf 22541666230281) (lf 22541666230281)) (node (lf 8633913991695749628042) (lf 9298239990318203011150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 108861583835156) (lf 46734814781461) (lf 46734814781461)) (lf 141303956054201)) (node (node (lf 1187857) (lf 6715389541134645952528) (lf 1187857) (lf 1187857)) (node (lf 7852236857) (lf 1062930883168428052) (lf 7852236857) (lf 7852236857)) (node (lf 9224371956382669815962) (lf 12616958000) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023647)) (node (node (lf 6107144219) (lf 14362001432) (lf 6107144219) (lf 6107144219)) (node (lf 68723570745373) (lf 945863680263340100) (lf 68723570745373) (lf 68723570745373)) (node (lf 15503777959) (lf 14765719644) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 1318945) (lf 9298239969427482083368) (lf 1318945) (lf 1318945)) (node (lf 15772377291) (lf 828737101985349640) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541484) (lf 990899676335702084) (lf 140753663541484) (lf 140753663541484)) (lf 10939924496))) (node (node (node (lf 5033517067) (lf 14228676692) (lf 5033517067) (lf 5033517067)) (node (lf 103365704237196) (lf 136355548954736) (lf 103365704237196) (lf 103365704237196)) (node (lf 121510599237829) (lf 118757188304916) (lf 121510599237829) (lf 121510599237829)) (lf 16846119099)) (node (node (lf 87970662154376) (lf 102264245534736) (lf 87970662154376) (lf 87970662154376)) (node (lf 135801968418983) (lf 778320) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832803997) (lf 14496972850) (lf 14832803997) (lf 14832803997)) (lf 3178765)) (node (node (lf 51131384569877) (lf 8855220867485170778140) (lf 51131384569877) (lf 51131384569877)) (node (lf 17248526497) (lf 108858631249990) (lf 17248526497) (lf 17248526497)) (node (lf 16846250187) (lf 6936777505910978658346) (lf 16846250187) (lf 16846250187)) (lf 3211601)) (node (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 891787498379329544) (lf 129755929673868) (lf 129755929673868)) (node (lf 16309182643) (lf 120960775323728) (lf 16309182643) (lf 16309182643)) (lf 136350381572120))))) (node (node (node (node (node (lf 155659) (lf 878296495806578716) (lf 155659) (lf 155659)) (node (lf 100616656707719) (lf 9298239971626505338924) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 118756383260680) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121131093) (lf 134148204068944) (lf 8121131093) (lf 8121131093))) (node (node (lf 11476787339) (lf 1117010368419266646) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 666607518017028104) (lf 26941189349415) (lf 26941189349415)) (node (lf 134704738771093) (lf 9002812830075578630164) (lf 134704738771093) (lf 134704738771093)) (lf 68727329235005)) (node (node (lf 10134659219) (lf 8855391997673941401616) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 1827032) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778327) (lf 107764488110136) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 85837127663780156267462668) (lf 8855274910680699322396) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17181376672) (lf 122610043666506) (lf 17181376672) (lf 17181376672)) (node (lf 68727060930605) (lf 882806686598234160) (lf 68727060930605) (lf 68727060930605)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 774711505823563816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 138550143057966) (lf 31339370061833) (lf 31339370061833)) (node (lf 1513271052884099088) (lf 103363488743436) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 8121147495)) (node (node (lf 11610988683) (lf 774698303697911824) (lf 11610988683) (lf 11610988683)) (node (lf 26941189333009) (lf 118756383383560) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804250415303) (lf 972892978165727252) (lf 135804250415303) (lf 135804250415303)) (lf 141304224522429)) (node (node (lf 117108525670547) (lf 1080949679992307736) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064487979) (lf 122608700391472) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 12617318460) (lf 1892515) (lf 1892515)) (lf 3440927)) (node (node (lf 6936696433977169445004) (lf 9298275991627431346204) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 118211393151111) (lf 120953259155548) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676909) (lf 14496170032) (lf 15906676909) (lf 15906676909)) (lf 3285391))) (node (node (node (lf 10134560903) (lf 1135001675037114412) (lf 10134560903) (lf 10134560903)) (node (lf 102816082665643) (lf 119859250413626) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410953375891) (lf 9002857861673805905932) (lf 120410953375891) (lf 120410953375891)) (lf 113643749955258445950943288)) (node (node (lf 5301985295) (lf 9297861653864642740240) (lf 5301985295) (lf 5301985295)) (node (lf 1089973376620322978) (lf 9932890132) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 103365502009386) (lf 1794139) (lf 1794139)) (lf 1007711)) (node (node (lf 14429905047) (lf 1116987273641295896) (lf 14429905047) (lf 14429905047)) (node (lf 1126003273486385306) (lf 891813887665029176) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15906676933) (lf 13556842570) (lf 15906676933) (lf 15906676933)) (lf 3359031)) (node (node (lf 1319067) (lf 9150404808059149271080) (lf 1319067) (lf 1319067)) (node (lf 7047094281) (lf 103363220307976) (lf 7047094281) (lf 7047094281)) (node (lf 8855513644349823500462) (lf 891813886658396216) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 1116994973108994106) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538124898317) (lf 136353669906516) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 120956211920916) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410180837560)) (node (node (lf 44533509398541) (lf 9150359758868735950864) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716799950966112276) (lf 14966669354) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 68725718556701) (lf 14093533232) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569)) (node (node (lf 12550643867) (lf 1117024657037197336) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 107759119622212) (lf 139100906021037) (lf 139100906021037)) (node (lf 8121032745) (lf 129757136912476) (lf 8121032745) (lf 8121032745)) (lf 3342661)) (node (node (lf 1319069) (lf 100067101294636) (lf 1319069) (lf 1319069)) (node (lf 15906463941) (lf 990866690986606600) (lf 15906463941) (lf 15906463941)) (node (lf 17181843692) (lf 1098997069488488516) (lf 17181843692) (lf 17181843692)) (lf 94568939094040)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 9150404811357684154414) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 1098953083654373384) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320661) (lf 1099008059235991656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13624500363) (lf 1080983768276009050) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 1004396184519131144) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 9002857866071852417044) (lf 134704470204565) (lf 134704470204565)) (lf 114852675792886373586534460)) (node (node (lf 12013723795) (lf 8855401004873196158992) (lf 12013723795) (lf 12013723795)) (node (lf 8120639543) (lf 1826920) (lf 8120639543) (lf 8120639543)) (node (lf 1827023) (lf 14497022008) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 121506572230805) (lf 8855392004271011168284) (lf 121506572230805) (lf 121506572230805)) (node (lf 1614019) (lf 14967046224) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 118759872757808) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178845))) (node (node (node (lf 4630618117) (lf 13087604776) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848227336) (lf 102266795671606) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 63228026216531) (lf 9395896332) (lf 63228026216531) (lf 63228026216531)) (lf 16712130803)) (node (node (lf 95118293082253) (lf 954842291477086224) (lf 95118293082253) (lf 95118293082253)) (node (lf 62125695672361) (lf 1062924286098661384) (lf 62125695672361) (lf 62125695672361)) (node (lf 118211661586583) (lf 1062930883168501780) (lf 118211661586583) (lf 118211661586583)) (lf 139104127525053)) (node (node (lf 116558702747794) (lf 819747494782369816) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550665754) (lf 14496292912) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 13153992772) (lf 1990851) (lf 1990851)) (lf 3309863)) (node (node (lf 8117414155484147122316) (lf 7895981175048344272936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177349128326) (lf 972854494452875272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 118761349333040) (lf 7584211023) (lf 7584211023)) (lf 3539313))) (node (node (node (lf 13355835527) (lf 954870335600754742) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 9298276008120105762874) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206032956583854226) (lf 1098955282677825548) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 13872528070710125199416)) (node (node (lf 13892722831) (lf 7600815242275805528080) (lf 13892722831) (lf 13892722831)) (node (lf 4094107699) (lf 1004411578487455764) (lf 4094107699) (lf 4094107699)) (node (lf 121510733439131) (lf 14496907306) (lf 121510733439131) (lf 121510733439131)) (lf 2105591)) (node (node (lf 10330320810210796666888) (lf 1116988373152940056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4094124061) (lf 103361073111100) (lf 4094124061) (lf 4094124061)) (node (lf 7047274535) (lf 1769552) (lf 7047274535) (lf 7047274535)) (lf 3522871)) (node (node (lf 1269911) (lf 117659019165736) (lf 1269911) (lf 1269911)) (node (lf 12175256455500754599946) (lf 115457848393736) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 101162049732664) (lf 62129722499121) (lf 62129722499121)) (lf 3359103))) (node (node (node (lf 92368171745412) (lf 13825761358) (lf 92368171745412) (lf 92368171745412)) (node (lf 59927477755949) (lf 119861129461846) (lf 59927477755949) (lf 59927477755949)) (node (lf 119311307530389) (lf 6936723450620822208532) (lf 119311307530389) (lf 119311307530389)) (lf 16980599027)) (node (node (lf 82209907429036952849072136) (lf 95667175669776) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 93696104730989123407855638) (lf 14966816828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832853205) (lf 15838576688) (lf 14832853205) (lf 14832853205)) (lf 2105597)) (node (node (lf 12550627467) (lf 7822176177757792567324) (lf 12550627467) (lf 12550627467)) (node (lf 16980091037) (lf 1004413780866187334) (lf 16980091037) (lf 16980091037)) (node (lf 7181262891) (lf 134156257230956) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 417827) (lf 9150422824656682041388) (lf 417827) (lf 417827)) (node (lf 15906463885) (lf 972878683709046792) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 1098987168514834502) (lf 7718199347) (lf 7718199347)) (lf 102265520603160)))) (node (node (node (node (lf 1204359) (lf 10469269532) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 9297996778346138517550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999912930287337614) (lf 1098953083654569992) (lf 999912930287337614) (lf 999912930287337614)) (lf 136905641205973)) (node (node (lf 9887580933094851559428) (lf 16644595832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218677297294) (lf 1004406080123928584) (lf 96218677297294) (lf 96218677297294)) (node (lf 9002984002601856041108) (lf 891794097059708948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139105067180253)) (node (node (lf 14161436819) (lf 136349106503696) (lf 14161436819) (lf 14161436819)) (node (lf 8120639513) (lf 16376389748) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 134152767569976) (lf 1892581) (lf 1892581)) (lf 3244315)) (node (node (lf 103914654638229) (lf 8855419025868775440412) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 990907373118521426) (lf 1613893) (lf 1613893)) (node (lf 16980484331) (lf 118760409694256) (lf 16980484331) (lf 16980484331)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 878304193461829676) (lf 13221568645) (lf 13221568645)) (node (lf 11342758024) (lf 119858981978166) (lf 11342758024) (lf 11342758024)) (node (lf 102158438020456222074355730) (lf 9396092940) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16577880279)) (node (node (lf 11610988677) (lf 1134986279256260624) (lf 11610988677) (lf 11610988677)) (node (lf 1466419) (lf 765688908842614796) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 107763280150566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445872513899808129212)) (node (node (lf 1237015) (lf 1116985074618007576) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 129757338239024) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 134153572876356) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 270351) (lf 9297933724652820332584) (lf 270351) (lf 270351)) (node (lf 7047012421) (lf 7231790284410349322248) (lf 7047012421) (lf 7047012421)) (node (lf 16175194343) (lf 129756868476976) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 1122313) (lf 1116999922186387510) (lf 1122313) (lf 1122313)) (node (lf 8633913991695816810658) (lf 131955220676686) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327672045651) (lf 101165002326036) (lf 64327672045651) (lf 64327672045651)) (lf 141303956283609)) (node (node (lf 13892706439) (lf 9150341744470226436112) (lf 13892706439) (lf 13892706439)) (node (lf 7852236851) (lf 118757188689940) (lf 7852236851) (lf 7852236851)) (node (lf 8191345281055680184474) (lf 134151828045866) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056431)) (node (node (lf 10330428900450345582600) (lf 12482723864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4094009373) (lf 909834883244310596) (lf 4094009373) (lf 4094009373)) (node (lf 16040911015) (lf 16375513168) (lf 16040911015) (lf 16040911015)) (lf 3506491)) (node (node (lf 1826967) (lf 136350717116456) (lf 1826967) (lf 1826967)) (node (lf 14698537163) (lf 129751499767816) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991998988336) (lf 891820485338775620) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539327))) (node (node (node (lf 2885787659) (lf 963886881576763476) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884139) (lf 131956025983066) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470319301) (lf 801722100888240148) (lf 134704470319301) (lf 134704470319301)) (lf 16846315739)) (node (node (lf 720655664502898824) (lf 100065222246416) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 14966898758) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 107764085456946) (lf 14832853149) (lf 14832853149)) (lf 3162371)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 118760544133190) (lf 516143) (lf 516143)) (node (lf 15906726059) (lf 91266445082662) (lf 15906726059) (lf 15906726059)) (lf 3440975)) (node (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 882780299124572168) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 1098987168515031110) (lf 16443662515) (lf 16443662515)) (lf 1335320)))) (node (node (node (node (lf 1335435) (lf 1080953531236483100) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 117659421818926) (lf 57727649128487) (lf 57727649128487)) (node (lf 7583965263) (lf 93467883945996) (lf 7583965263) (lf 7583965263)) (lf 1135043461982863572)) (node (node (lf 86321394720907) (lf 1135039058432458864) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071952929991475342) (lf 1004413776705437704) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248573974) (lf 990873288056635412) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 141304224719069)) (node (node (lf 46731190542357) (lf 9298275985030361579536) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 122610043404330) (lf 136901614297257) (lf 136901614297257)) (node (lf 1876131) (lf 12617121852) (lf 1876131) (lf 1876131)) (lf 3490077)) (node (node (lf 103914386137229) (lf 136349911810076) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276495052932) (lf 122610312216668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980517101) (lf 108857020432432) (lf 16980517101) (lf 16980517101)) (lf 3260771))) (node (node (node (lf 882786900221427845) (lf 11543273516) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 118756651433996) (lf 133605361361107) (lf 133605361361107)) (lf 16577650871)) (node (node (lf 3154255887) (lf 6862891436130552741904) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 945832893937762316) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564376788) (lf 129753513033766) (lf 14564376788) (lf 14564376788)) (lf 1056887)) (node (node (lf 12282159251) (lf 954857684640038936) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 97863514972210) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 13288407110) (lf 7852630117) (lf 7852630117)) (lf 3375413)) (node (node (lf 778267) (lf 9150368779262130241576) (lf 778267) (lf 778267)) (node (lf 7047012361) (lf 93467615510536) (lf 7047012361) (lf 7047012361)) (node (lf 16040943791) (lf 7305793459875714990136) (lf 16040943791) (lf 16040943791)) (lf 3187075))) (node (node (node (lf 1677860873) (lf 963877535123947578) (lf 1677860873) (lf 1677860873)) (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (node (lf 64327135158293) (lf 111060607123476) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284696)) (node (node (lf 26939175854093) (lf 6862963493724590800912) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852204053) (lf 1062972117538930708) (lf 7852204053) (lf 7852204053)) (node (lf 1810525) (lf 13153894448) (lf 1810525) (lf 1810525)) (lf 1958111)) (node (node (lf 6107389979) (lf 14630469656) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 1004418178778546244) (lf 12685107373) (lf 12685107373)) (node (lf 1108016365720617126) (lf 1769576) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178821)) (node (node (lf 2214830105) (lf 95669054717996) (lf 2214830105) (lf 2214830105)) (node (lf 14698504331) (lf 882780298319101960) (lf 14698504331) (lf 14698504331)) (node (lf 140753663541484) (lf 107759119499332) (lf 140753663541484) (lf 140753663541484)) (lf 13087408144))) (node (node (node (lf 9597722763) (lf 1117009268907638868) (lf 9597722763) (lf 9597722763)) (node (lf 129754989961386) (lf 138554572243056) (lf 129754989961386) (lf 129754989961386)) (node (lf 134705007239381) (lf 990873288056373268) (lf 134705007239381) (lf 134705007239381)) (lf 9298289549712696230074)) (node (node (lf 1204243) (lf 8855274904083629555728) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 1826896) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 139103053717661) (lf 11946229810) (lf 139103053717661) (lf 139103053717661)) (lf 3326221)) (node (node (lf 51131384569869) (lf 9150368772665060474908) (lf 51131384569869) (lf 51131384569869)) (node (lf 12617973920) (lf 1062972120894373958) (lf 12617973920) (lf 12617973920)) (node (lf 16846250155) (lf 801734197529428010) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 88859811120682653817520134) (lf 131952938975276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682572) (lf 972886380290555912) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 14496366672) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136352529055768))))))
set_option maxRecDepth 524288 in
private def p29726 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb61ba82ec865b0dcc196428d86ee0a321ccc389073110ce1c6843288630e342184437871a10da205c50908151d663ae87588e9f1d743a747318eba1cc238ac75d0e291c263ae8708838b1e640e2471f8f321c7a3b5c7990ef51c1e3cc87068eb71e643b547138f321c4a37fc75b0dfd1de63d587788e871eec3a147878f761e1a3b4c7bb0ed11e9e3e387c48ea71f1c3a947418f8e1d02394c7d10e511be63e886f88f0b1f443c247738fa21dca3a8c7d10ea11d1e3e887468f3f1e9c3d847958f4e1e520b0c7b302c11e4e3d987928edf1ecc3b7473d8f661cf23bec7c10ef91c8e3df87228def1efc37b477f8f7e1dfa365c7d70d951e763e986ca8f371f5436547298f9e1b2a28ac79f0a291c9e3ce85148e471e6c28a41c58e52071238bc72703891be639181c482c31c5c0b040098df2002237bc6f700110cae1b9832a865f0dcc197449f8a0e127a206c50908190f3e1c583ce87a70e2c1e943cd87160f3221ac38d08693bc62858ef0873f0e3c1cf41358a1604d276dc1f11db53b8e0f98ee29dc307a475444518bfa1142732c3891cc9398e0fa8e629d170dcc7454e918a163a4271ac4f91c691076287841c84ab07cc12a425983e6096212bc1f304ad135628584d487c70e4c1f144178a1e105a20ac50f0829106e287841a842b07c410a421183e2084210bc1f1042d096e0f9825a9c53021c71442c583ea0b12164c1f50591112e1ca844a841f07c410743b187220ec225dc50d097512e628684b8896f143425b42cd83ea0b32163c1f5058d0b2e0fa82ca84bb07cc12e43b387220eca1d7c391075d0eae1c883aa875b0e441d6444f872a113a259c50d096512d628684b489bb142c26e44d98a16136226bc50b09ad136e28584da9bc70e446f14ec783e63b1a299c5331dc13a9e0f38ea69cc314347304e8983ea3a22780c5bb0bc93bfe0588ea89dfb03ec02682128e1f1eec3874efb841e08542ab829a8e4b1c940e24ef98a4618723c5c7990f151d2e3dd874a9def01340ed4ef582ce069a779c55b0cc13bc60b881349ddf1b8414a81da9bc701542ae83b2994f035406880269927329c22f845b1925329e65384671bc511361ca844c9ddb03347294eeb8192076a390c75d0e413ba633a8342873f00dc1cf4ee78b6e16d429a47b98f761ee2772c6cf0daa1ac2226c5fd022e1132771c3930b0214d2770c5250036085276fced91db53b7628684c09db7012410a4ed98ab6155c3704ed784de09cc6104ed5872a04342264ed38cea0d12768c6ef07053b3e1ca844c9d9b00d4037428b817e0a2a765c675068d3b260b381ac9d8f1604047825a9d8b1b94302868a9d87079405780f89d83079c1bf4ebf853237962e185bf0a69375675f8de5077e3752122c26b04893afe1e283b91be13af636a86cd0cc93aee373868a9d7317cc2fb83489d6f00bc39947978c3e17d424947338a820e62122c5410ada0e240f68077005e091439983988ecb1e5c3b24eb58d5a3ace23f861e9d631484291867e9d5f146428d867e9c6715747194ead8dde1ada755c5b106ee0aac05f82889d53033407c4ea786de3a9637783849d4707a41c24ea18cde1bac3704e9f80fa090a74ec0cf01ed114608b845085df0dd41774e9b8722013c06c83b28583009c71b82c106053a662868e39004e058c0ed47358fa21cd238dc7c70e3519c665c82211a1519be338866f0a693a5e0f480cd01f53a562bc85c6842707c41094e3383e238ca749c6f3063a0e1a07ec1e901f9106628780d908313a4633b843f09b13a3e0f480fa9d1b00e472780269d1719b40af832e9d1317f408b82c89d0f03340d8c1e901e906be0d781c7036139f628a8e7d0b1d3a162dd85e28ccf00e40cf812a8cc7199c36786629d071e143e8870a9d031a0c2c74e7f8056039404c4e7d8f421efc3cd4e7b8b9a162a73cc5cb1cef15ac2c54e758176062c0ca81da9ce7011c022800b1cd239c619b81da9cdf1d843d1c7b30f4539a60cd80f301751cce73487329cdb18fc0a383029cd70f046e8476d8eda39a63df875e9ccf0054006806a9ccb150c01884670731398e2fd867d0595398631f8147096d02760bd809c9cbf055472ec64d1cb71c4c3cc87bc9cb3121c0974e578b72178a72ac1cb03920a7436d83049ca716ec14e4e5186ea04e431582f10c9a16463a387d10f6904d633984d8825f04d4007812e8b1b2eb41388bd680e7020c05d407180e6002c03845118b2214442c645e79c9e04aa2f0c5e10da2179a727c109020e076a726c4b10c8110662e284188d77143c2e2841c8d731ae436686ba9c97143c20c4e3f9c7e1cca724c7bf0ed9391e1fa8d549c8b1efc39947838176007409546fb8df61e0a721c76f0f661e02720c76d1c7f1efc3d04e3d890a38ea395c7bf0e5538ee1c7839e8e0b1eac3824e39828205140134e37828604fc0134e358ce605a426c4e3380aa0852718c50b07ae1062717c3611c5b079c1c2462580ca019c013461f8c4a146c30f4e2b984233bc1358cc09c5307c414782549c4f35846748271186538966b78e2399e209c461d4e21839607440d64e19876e0f145ff4e179c2a386470b4e1f9a16347c1678cfa9c3338646954e159c2a0b741678d029c3b336c16e8cf09c371b340b383449c330b4c67a4e179a0a385668b82d719e5384e026805103b53846134826f1981) (ReplayFast.packedGroup 6 0x421e2a28622a087151482150858a52186a841c4c9086942063b18e64a0ff0e642c5ce6f0b151d963b28e64a0fb007416247ab8ada1eaa83dc07909920f4a83cc46d0cc941de0248fbca0eb0a0c13e857704b9415612b905504a941ce3a58716a0e304ec7fe906f9cb60542836c217009208f2835c4870cc941a6294861ca0cf17d4086847b1d9d419616382c50a46418e00b8216a0c3148410b45d78562175a82fc581011e097282ec56f07a1416e3c5849ea0b3142406381c4a0af157402a8216a0ab148400a8216a0a71284828c04b0761413e03e856f07a5413603c809aa097128425f50498bea186a823c5391cf541162fb82c69ed300f47b450438bea1aa431150418106095276ac4a11da940fe2f78105086540f60868130a0771524241839e9ed315247b45039807a38ea81bc549073d40d61b9866b0e5140c629183af206140ce0f981f1053140c622484baa05f1bc42ef4f498bf63d22124c027194e0922816c6110c323792815c29b053a092c1028534a053072c72550278d9e1b6c2ef502582e619f426c50238192032c013502182b619ac197501f86d60e120ffc62d027a07fa80ec1e920230c84808501b853a3cb43688e2ea0330d741aa89eca02f1d2c3aa50158ea61e72809cda30772366a808c6f3070d403e5e28d130456336a806c46d09753a3604181f31d19402e27284e314d1402618881390c5607fa803cc3704e233b2802cc2504e2336a801c94313fe279c2b08798a003161c3474fff828e12ea7fec6290c910456290825a8223045408881da9ff700dc0374ff984e2359a7fbc43909653fd6006801500dd3fce4b88977055e26727f8c16703b53fbe0b3834681ef005c00c801b002a07940588625019603da7f6c16907ba136a7f5c6cd0bc93d4e02f8f529fd313f47978163004d3db612c85bd1ed93f9e20f8a589fcb02c407e4fe38b8a036420d4f9d827a3e727f0c1971c9d3f7e7d88e169fbb020c7edc57704b13f662cf85e09faf0964043808301f13d461b48f509fab245c2108a589fa7059c7694fd18bee18827b2cf9702e63d941a34fcf827a18b40e2874d05dd3f3606a820b05391c6601980ba81c310e425b40df82b60dcc0f080e10302037c07187170e1e0532070c71d0e321c3c37c80e102993efe7df816d05893f2e2a2861c9f3f17147cf4fc9852e07541834fbf9d123efc1634fc78afe096a7e2c11d03be060a7e1c6690d193f06389874c9e2b3c540c44f2b9e56060a7dfc5fb09b13ef601a806a9f771c240354fb981720d947644fb783ee08d20b1c163024e06a2745c2b91d153ed615c832e9f5704f47d54fb38e821c327d8c10b05893ebe0a384b89f5b0acc15889b49f57141c1b9862d05723ea61778fa78e9e1b2a7d2c29d0406082c1914fa3994e0a727cdcf9b08721b5426c4fa1872a0e4c26b4d85857236127cfc0d905393e7631682ee9f3710e426b84b707be38e27ccc4191d8e1eba7cbc3df02e2136a7cac03500d63e4e00b812a9f230f5c7c74cad8c1204946564e739ce6060279acf350eed3e3e36686d11f1b136c7c5c1d11c95061639081849e0713bc7814f2b8e3e1d5a075c1571e5603aa7c4c70f0e2d3e1e01c80729f0b1c843454f83807202ea124c24905353e061b987510df20cbc09b82b706053dfe0e884da9efb04747bdc13902a13de62ae805507613dde21c83b09e2f0d7c78b47af81b21eba7bac0b11d393dce04782589ee300d438480269edf074407d4f6d8b02392a7b5c55907613c1e3398f069ed3123c71d4f67821604c27b2c25904aa16043e64f5d849a3d727b1c23f068d3d8627e861e9e7f16e479b4f179e2e091c1c281c703963cfa7afc20b1ebb0af40134f5b8dea3a8a7acc0a91d313d5e02b815482cb058c0b280269eab05ac0ed4f5382720552752c1e91d493d460b38eca9e9f058c09381aa9e9b1bfc3d24f4b8c6e1b827a4c5f90dc13d1e0f38f458dea0e127a1c5b305113d06025806a8ed31da41e44f17848e1b34368834703a23c5a79fcf171e7b1b5c1a34f3b8aee095a79cc5491c753cde37a85e49e6b1e1c24f4f3380be03ba798c1691e0d3cbe05a812903513cb614b829d0b7e096a795c70f0e053ca639a87009e4f019c05580fc9e4b031c2064f238cfa1372790c27b01f93c7e2ce85349e3b18b409e849e9e37168c2f04f198cf205ac16183489e2f091c14d4f158e3a1c3c0a847cd82e6136a392c71b0e491c8639087cc9e27033c07d4f118092084a787c5b9019e395c07c83ef1c953c3609d81549e1705a426d4f098b0a100a783c3d709b53c1605880f89e070f5c77fc1730cfa136a360c11f0305176e05980f88bab176c36085d49df7033c07c4edf819a0a6a74fc59f1cad39a60668e689d03120c6744e758b5e0e8c2064e738e361c32734c5bb05351ebe2e2829a8e631cc43d74e518df61d8a3ebc7a70f391f561128cec8fa7120409747d183ce0e1a384c045008e076a2ebc0ed0bae1c243d747cf8b72106a3e3c5bb05311f1608b85fd05951f06005801702651efe01c8e748f77005473947b383e23bea3d8c1f11dbd0276016809c8f5714fc7404799862239423bdc1e71dfd0a2e1bb828a8e670e24399475d8ade3a7a1eac0331cd10a261bb8288848707b412142f187160f520ffc37505e107ae0f581fe83f707ac0fd41fd83d607f21e8c38b07a1)) (q (ReplayFast.packedGroup 6 0x2e3a5d1c62b05dd2e7e041807f05352e3e21c8b82971b0fd407e4b8382d213625bac911084229525b8c03700d52dbe16f8bd896db1b6c36b85ff1dcd2dae02983ac96c7005c0a0903096b72d6c210842514ad2d6e481841f122915e62bc83e296ab15541d74b318db614340a284b91657013c0ed4207840e0c12594c227045a33b257dcafb165203940748c3e96532ebc0738be495f7369c60380e318952ba663282d519f92b9e5948ae715f60efc5744ae796522b9c5fb83bb17f52ca65958afb16522ba2595cae717e92ca657d83c71ba52c9e6a983bd1a7d2ba65748dde95f70f0c57d4b25876e0f0469c4b0396060edc1da8e06960737dc1e08dee95f70f141dc8dec95d30f1c1de8dd695cf2b9c60583b717f92b9e1e083b518052b8e7a482ca95bf143c06781da95a707c41c8855d0cdd1fd67ff814708da12e23f9c7f30fea14d2276c4ed159f1e4c3c049918a0e29ca494c92902462642552c2b905cd2a862f282370b6e085a54fc36d1d492a462de8534951f1b5c7254a898106096a530c6d10dae1ac2489c6eb0cbd243e06785db83d2176a483c1e51ee91eae0f3838289170b64574444b89162a3c22547a38206420a3b6c04900d51d9e15980ee8e4717dc30e448b89161c8c5ad83bb08951c8e24180c48c170cc4181458fa1ae3ff22c5cffd0f0a1ed22a6c4c9214641ea245c3b708971434287876c885f0eb40058e3a885b067c7c1442b8a1a143c1d543d184623b6a1c4c08304b100ae0d1812e8003000401583e7161e026e5448af280572b240158001160e2c3c8638ae708562c2c04d860b15e5026e2b6826b00ee14e41c4802f07a22c5c58390d51606115475b82450ebe1d9c3b083250efe1bfc3d190d90136163c57484e50bdd10ae4838b0687a30e2423087ab1cde3ada0bfc60714d900ae587802b000104ce00e813280572b7c8608b7f076e2e943058b6a800b0b9c3a187548007042c095400182fe144c1e8802f0b162c3c36f86d30bbe241c015844b1626000455290cf16ea0eec5c64001812607640e68001091603e42158b8e800314e401780050002000c2868b59164e15342b585cd04e239ec3d08e490e460f4c2f5842f085a2db42468a60885700ac1dd85cb0856039c54890cf165110ae286850b0855241e24080c48a831b4c36f85e487a305fc1e88b130a82162e1f88af28a832a2458743d182fe144c2a0858b15f6161422583d08b171504289817f04e209cc59281a3159d15060bf85130902162c2a082711661162e2b58b868a8305fc289848b08a62c3c29c844b0a822e0c5958b59071a17342c58eb68a8305fc28984810916114c5878b630a82172c2e68b2c87a32c3c29c86df0da62bfc2ee8e7915422a7c3d08e4907a2101c8678af68857241c489842b121d2a8603c85391cf23d3473f4a9f8a72143454f8aa5154201e42b585cb1cf21e8472483d314ca10ac5384acf825e144a558c57704b52a261e2879f876e0f045b890cf1541112e23a844a8edb2b8c6f18af682ff05fc289cb0f15a60eec56790cf078e2a220bfc17f173e144c3b6879f0c16432c36986dd0cbe142c5ca84c914f11e7e289879f152f2c3c5d18a93a19e2de4547c3bb171d1e7e32184851db91db65c3860b890a0312289cb9f160e2bcc2898afb161e14f43b683c50c151db6017845520f61db41cc460b961e43543054513960e2bcc58790d50a260f14305caa5219e0edc5ba451395e62c3c28990dd0a262bcc58790cf076e2dba2b4cf89029d144e0bf8b170a262e7c5838af308aa00bc587853d07321d7c3bf84c9086a03fc23d856f0ad61d8c3ca879f0ad2434c859860b0d0e0f145498a97151e2ac4868833104ee2c66006825a8a9b1434287854f0a9a2c646f18b54a1bf00d411890b4973f438c86f8485173d436e01e8b1f8a8e38ea0bfc17f163e436c86f50e3818a2e7a870c5770b55437e04983faa1bb0f1454f50db8a9240e258fc0c515b105fe0bf8ac888f713242f7417f890e2e7c5878453091e11ec243817f163e2e1c579856f0a7a00bc1cc875f1c9241ec58150d98bee2bbe08582ca82ff11ec2478453161e2bcc5858b0315f614f40178399099201e43af87670ec61dfc37f87950bde2ba42fb810b05960cc4577817f01360d6427650938bee424a86bc7b90f354356237844aa1a700d4868c12b02ee13aa867c50d0a1e41fa866c5230591432e23c844aa19311ac1cf47ab84d61eaa863c50b0a1e4316047858107c5430e2fb82ca8def005405d40c58a1a12fa061c0c3018a1bda728c02f1ca11146286850b08a14306286850b0a1e0eac1d68521002a0f8a85fc03d090a04c285ec9650c0a258a85dc92512be13944b250b98cc2130a7a1c0c71e85405633690151d1542de529841f14e12e8e5d18aa9078e2e3a85ac04900dd07f614381fc88971434285810d089511461ca8450a167143432184c2a0ff012c1d645418ad6150483f50b183e208d2857c477073d42b63788664a157010c0fe4fa98c563ea2854c79d214f1d4c19750a597860b645d950a38a2610d2850c3311d8d427e36b84d4a13b19cc26a509b8a46085284cc2590a42084a04cc0790131425e0b484dca12b131431984bea1270cc416543d180f215ac1e8509185e60852847c6750d65423617982c8a11718fc7ff4e519ca20e62844c65b1d6917be08285ef0869) (ReplayFast.packedGroup 6 0x1dc883817f223e146428b91230b8e0de406780f907124494019851b0dbe1b6c0378323002e1c247389100a24b0de406780f9006601bc025841707d2152c32d8d60a2473b8401990ef819a0de48775121819a03cc01990efa16a43ba88fc07102fd44765fc90e72236020c1b08718a23735541388c2ea23309946645117877e30aa88ac173069105fe0bf807706f2420a887d10f1ad5444e02a8212a2232ef410f8bd4a1e70144879417f80ee05fc8834d619ac209946674e5d8c56397476e4c3999aa098c61c510f84ca334a873cd5517f209c45448c2ea1ab1d043a447cd81a243520bfc3790a32145c36f87cd063608dc0bf85c7042e002c00a8051009a01547b681db21da26a4852c27104ca307a5ecd0a517b138666aa8bf904e20a441c48c2e8f9b0de487588f10b8a2d6c28b8bcd1aa62fe41df87cd166234e25fccd5504ca33320bfc5c5046e080c1488b5502c343b41328cd3199a0f1c5df41218c0e048c65541018c0a05fa03dcc111c322fe202cc1d121ce0a5a004c6050dca030428481e30c921ef43da87130ed6071481a872902a20554205810100f619a408e812100b2058400449bd82e605a41b848f1937a235415088f0937b0a8c15689bca21b22cc151894ca1eb014c25483b09ce30ccc1654cad933a29946568a7e96632cc473890f4995f1c3c3a587b9195d442e3358faaa1eb171436f83b31d36005487a4caf9746054416c8648994732bc6514e019bfe17347004b318b8a2cc2738c5c50dbe12a45aa801501aa39c2657c5d10b9e32ba651cca30b9a3282174c1230c0e0ba2884c6d113f201c2883d0eb13fd441637286050c91440e6af821f197544060248047060d2ff65fe90ff985e038c5e646f780161bda87ecd5705a633ea6b3cd6b1ace350287dc8e3056626c287cc76b0f7926a60c880ba91b726a415482b311b5416601c9058a1ef24e4154892aa107146428b9082a1eb014c738cf2d1ce20a5a598cb550756005406a8b311e5a0cdc14b50ef80de1b7c00a870921de3912879c2f9042926a646482ab135143ae87985cf21d543ce6b585d11aa943c602a83aea1df0cdc79650ed9ad627bc5eb50eb8b9a354a3b4c7690eed43a622984c4a03f1ba480f50e7866e022c79650e5866e096a627cc4f01c6305a871c8a7056624aa86ec6df05920b1c199810f03b543560418296a1a7072c0cd8073052d43461d1849ea1970d8c1654fad9f5a239a863c15103760602859c567136542be36f819f0bcd428e0ea80f4a1073a5c07d907b819e171a4fcc1e9070d278e15589e293ef27e430289f6a0b3067c3c14f15803a02ea6ebc4fb0d611a160ef8f1480ef01dc3428dd693eb080418246858da21a14693826f20b238b44bc835b140e18644fa812f024a31a282cc5cf1aa525d6091897491770acc45d504788fe1312821c65b09891a1636b86d10d66349c1378685140540c6315864c8d0b1a146b6502b82e61372810c1e5016203d280fc62b2033174c3268faf8f721ea2722c0cd052d375e6b580778da201dc1c04d67876e34d2536c2910b8d27b64f689b291bf18243038a08864f071c0e880f483db07940d340778a36146436b86d11f5e174403b832703da274c1378265198e020c12c85c5078234642a4839b07e60fa43598d2b1a4a34743418a6d14ba119422b84071a4631646908dd71a350c9e2e885190a2e1b5c3688d29064e09844e98cd5010609642e28291046e0f0469a854907e60fa43598d6f1ace35243438a5d080e350435bc04b075d0c9e2e886d70da20c9c2a4839b0d6635bc4fa8609140d0c9e1e08d3480ef3ebc193807704de07b62e889fe80ef146403b88df13a60fcc1f486b680ef174428b89b3043e08ac65a8bc700ee1f347888cc7050a15b482387a11c8a07b468e83e911bf0f0468c43278ba21b44694832704c233543e68cbf043e38b41ab8972864f34a436b86d11366087c1158cbf11be0c9c30986b2a00317145aa4fed88a6187a4f7c3bf1a81274e4e9826f04da30e24e9cc2704e234a23e6c5190a2e400235bc6d70da21adc6928d290b9a09946638083151209641488cb5043e38b44ee897309ca1f344e949ed8ac226d2193c5190a2e2f5c0248f1121220a447f68d0119aa0c9c4f6856313dd38fe69a83c517ad237e28c85170da22f5c02490911fda237a03bcd29184e17344d9822b178e3c441428291198e15b403b8e3f208d400614882131fff005412c4fed8dae0d0c1a28291011609627d2c29104ad237e1c28e2d1f4a0acc0f488bb11be0d544744fdd9aaa09bc68f4fcf843e32e27d7cd551a3e173413789fe9f4b25e480c8a06849340cc1244f759bca40aa7b2c5071f9d3d7e36b8fea9ea703547d24f3183ea3d7a160c52f05811eee13a87ba9e5f401c6b54f078dce400276ec1e31ea53b5633e8f64995b139c65647a388b21e8a75bc02f073139fe1bb90589cf713f47974e75883e39d203bc26b00ed39e623990429cdf1bd41c342078286081a3fac63f0fe938d62a490ae9bdb0d548104dd788de3b526e9c4f71fd9360e27a8f068ebb13dc79841ed83da1d726bbc2791fb91f3e06787ce9a5b142c71a4c4b9b060a1c6bb4c03838e074407c4bfd81ce03a45d64bfb87760f046964bf7877634ea121d00f04522f5203bc0770ada090a5fac03502612ebe31f8fae974b079c80f4b8f89e6))) (q (q (ReplayFast.packedGroup 6 0x23164628972a3072774156891c931f0474091898e92eb04744ba518194020c444f3517f8c560dd436885ad1c5e3a9c5248a7f057219ac3728fa79f4e2e8a7ddc6d10b5a38bc75388fd123219ac81a86051f7540561ba9014a2fb453c4ff517b863645e61008234a2ef1b4436d9175863a19824bcccd704c630ea462c979055a23128b9c915055a27fa467c8cf056226b2869cfad055e434a8b8c22b22cd41ee36881e9070a41ec857916f995a17448b3cc6922ce35b2656cd5718c20b6467d46c58c0a1b9438687130f4e1ef434486c50c912cc64ed82ad12351c760bf8b30826f04dc38e89ff229e1c742e28cad00ee151c8b78237040645528b7c5c516b6145c35b8e82998b30941318cc4a29f24541518a22a1072314151897c9f5f18143474cad9f5e1c7609b80770e3a1b440f483852106169483d80f1215e151c2a2851f0a3a1b7c8a780a307ee18940888499195944861318c288e3b01dc28c851722421b4438e5139806603e280fc561203d04de89c81371f5f182c2e2807100ee151c5ad91528ba7174c7d7864ea2db033436881e9070a27e436b86df21de1ec40068f2ca27301dc09b85190a2e44e4890c5c7019e07a48b6471d83d20e1438e912120f545b6841907b00660fbc037916b8096105a8b3c2d919fd44e636889f903d20e1409b88eb8e3a23ac87750d78dd215842e987a90f72193c6ef82af0c0a27626efc605140523ae019907a8f9b1b4436d83210cc11cbe15282b111e504de28b80770a8e459c09b872e8ef30ed46994765854a0ac4475472f82aa171435b8b5b1d0505560aa82b10556277a0aac8ef054a238a09bd01d026e459c50082a5144a1b444fc901d0b8a296420f823100ce0552313d1390ea907ee33490d682ab033436f81e90da20e1402c81db203a147c28e907b0f9a38e42618d4e826f45ac15286e90da207a41c289f90636459c118830900ae086403b85470b0a16b42b08cbd026e04e431590310ef21ef420f871302aa077c8a7897b0b8a262a09bc5ad0ac20a9437480570dbe282c2e280cd00b228c40ed841f026e1de42e98ddf0c4e1ea40fd870f0f721cbc0a987650c9d45ae36889f906360c240f4916700ae1ba42b089e7027240c43de871320f6054c058811d12ed459e11e83210e3a0c6c11b81f722ce28048b4c2b1122d459e89a89e7056223da494c11d125145960f28f049e6b3cd4206516384da30ca80cca570f1a29c2741cb251aa539d615b8ed28f1b04ec8ac87899d0605523bcc6e920311c560a0844e836f04e41d1862d093e1e243c687790e2a39d40db81549bc32c0c6f04b25964a34ba8acc13b22b145866a9822b1799457e0e78306a2bb04e45d14ecf89b613540b68ecea2b70e8c67c51598746455e314849e9ce7077c7398150a2ab2d545734dd58382103203dcdd500f544d62b09134a2a72f3469783c51aa501de28f8076a15f00e48575151815a38da7c4cf8902a1453e0f280b120f5453636889f8a297044c0ed5149883e27c28a3c62b0272397a8a2ce5b02a9450e26284390985450623784baa27f1274261513d82aa396c324513b828e0c1289cc70f02ad44de240802aa26b1ba43cc5133806e1db2884c01700d542ae3158139001140061c0838703ce0dc27e1c55321552386212841f11c139c60898e708c8f1b440f48385013e064432347cb82ba06147e1471d83d2420a323c1e90da227e40669001203506263238187830e06cc0c446478c0a1b9c38e871f0f721f2c762868f0d8a191a883c6690f35439e32787bd0e26055e0ab81b502a5400636b86df0da21b6c8798eee9f771f0c3444fa5a1ce26c2647c74b1745191e2e6864693c30abc15988e291cb047465148db8c0a047464748bb91b60abc45d48db91720ac44b5460b91e2236c4d988e5054e2782175c3af01aa0a5a0bfd11300aa400203bc6d100ee441c0bf82eb22120e1c0e48fbb187208d428c85170db601241488fa50c16085a898c8fb0562254a7ddc6d113f23eea897c4c5098611a425d512b84ca331288fc16b0c494426175817f2211443e67982d918ad086e114821b19790bae0bf910700ee146428b86d10db60bac1c381c9221e08cc61c82911f4a09641988015223b0c0c10b511994520a8c48d48fb91f60c5c18788aa91f723ec18688b4a21f1b444fc858d200a089c8878bfd11a9443e11390e78562234a869c8d70562276a802d0051a290bae0bf910700ee08f41754e19917a047445449539c320c5c18789529c3328fc18689668ce3355c16f8c6085d71b441c389f90a3243ac47885c516b638646858bcd1aa62fe48738e5521a632e433883c50662271401d82eb19ed429602882149c7f38fc6b54c39a14a30e20bfc077223a05fc1bc907b8a32145c770907b01f105fe88f817f223a019c1188077220e146407980f1064244ac1c48d610a320e248878bf9098a0f041cd9118a25b0b64628512b8a3a145c36f80591c8a2cc40ed80831c72130c5fbcd4f17ee357a6a1c39b0a9533e66a18c5d05b233e288cd1191a6944a651582a3123926a604089a8a23b05fc03b911d220d448e544836100e5447628c911d1f763cbc1dd83c12246012c0358037224a34d27ddce67006626a473386df00660f547dd5127808e12ea6b3d1231e5e0edc6b3912584e230a2891cc2b04e23502478c8f105620a9415788caa23f) (ReplayFast.packedGroup 6 0x277c1bb85b70b6a07a41c283090b5a1b6c5018ddf0dca473c8e88e2f13d619ac77e91c50b1e27ea8e8ca030dca377c4bb837103be047415f907113f6051c21d83072226422a8e7c61f2311473608e906ea39702c427e80fd01f2300c0b181a9006a408a2c7c6290b1d47260fa83070162471e0ea80f89baf167c6eb4e7f8dae1b6c15f8e7f060d47160a383070186422c1d786b7009e03ea8e1c6d70872422c26a855507ae3a528c4c4c51ac537a66f48a00a1bb0d3c06f4de980b6238c4a190dd1bd21b441c381e712ee0e041a581c90b9227fc2dc89f10a12078c18b811d2312279c09c862b238546262e489ff0b7227c42848077107a210477385b70b6a1b6c103830301860afc4f580df027632244fd4de980b6277c1bb85c913fe16e44a186d10b5a0c6c6f48ea71c5e46226f4c31b13ce18ac4a18139061217244ff85b913e2142402d89df017e0ddc0f18977023a37a41a591c381be27ac1b18a031bbe1b948c651c180ae05326f4c94302721b5c3688385038e37a438581509bd31d1c37c82ef02b60adc6f451bf887612da8dec1c707091a2e273868aa1a3016c86e45c98b92250a644c3af2115172602d85c9191240748684e7f839e0d225a0c1e51e0917265008c8900b62d0429185c90a52171c0f48e7f1e0b033c78251bb823a0ae48dcc1511f822e8a8dbc43f07ae13528dac1df236704748c651a58ac219325a0c6d1234a01dc8d98ea71c5e18741638a010da232247178ea713f20c2402d85ad168146ce5008e7f8da232240f48385069627e418491a500b6277c4bb89e703be04e408e91b306c627ac0ad82b917461d3438f87131cfe06040a689f10126015c74e51b3a34a1b4464489f912ee04744f3862b0272077c37483091bbe46328d8c03902553e9e2b885aa96831ba44ef89eb13ce280c6ef8377057219ac09c862b16823e9a8d7c1f103ea0c028d6c57b071146ae36b86d109f61ad28d2cc8900b61b4464590d09e5737b41aa815b1e5546665aa908aa1a326c47e1c2a913bd192e2b0864a9e6b13140904c8b863627e2644c05b02a92a462e08a90907f0afc181405b80b616ec4ff483b99161734644475b887e2e0a39dc5c50db637945b18624827b04f486846bf8d7e45622b4c1230c0e46321e4c4bd08760aee25b84b3028a0eba0dbc395072212ca061c1f5072a17f429a405b836e08642df85c30b8a01dc2d686db22f6250c4f889e722e2142420f83750272016c80e90110642238c0ee81c903ce017c060919912ee030c79a89fa818712ec21d844513e627f408f815d0ad1016e4a189e70272107c41d883f050a28048c085610dd244d481887bd0f6a1c4c3ad876b0e8e3b745d182b50e761cac7e182bb081a0f2402d80c291bb0c3446e519f858a17fa8ccc6b7075e080c11947e98fce1fa429a5171907a210429a516da2e22f6287dc03300dd24fe1708d6292470b6467e46bf8c521e143da864c836f170c36890fb03d20e1438e89f90612469c2dd9199063a1afc4ff80770b8a1b4436d89b10aca06dc3f4893d1bca183c32f84bd12820e8c69f41b78b8a018c8d284bd13e227ec0db89e68d7f16ec4ff86d121f627e48cc831d1362248c8b6893f0d7e46928b6c0632349248e87d86d113f2466418e89b10aca07a41c28077234e171436b86df0db6196c25f919f0fd224fc6f28b630d7e45b45ea46bfa1f6170c02b86bf1d0e04943238922a33f12fc4d885650da207a41c291a70b8a1b5c36f86db00c621044f98de502462d8c8cf916da2da1ec45fa8e450662459a8cfc0cd03d23a1c8578bbaa33316ec4ff807721f6469c2e186d103d20e1438e89f90646467c8d489b10aca130c2e28df1233227c28d4d08b072a10ec6f2519f8b7627fc262919f136142ce2b090b2a1f716ec87d51a783e607c472251a58dae1b7c3688bd10f62440a8d1c5bb0b86015c35f8e87023a191c7f9497592ea24fc0928922a34338e425c46bf8da207a41c280cd0d7d467e50085631abd1afe02b822b1d0e42bc634464f8bea1882325c64f0d7e192a8cec6ad0c3d43ee87d89fe9f5b3eb450242438486089c807519b8b36178282dc3a3027a416a86ed0dd136146661d189fa8e2b12e438a84b2a32f021c12c4ddb9bfe376c1db8deaa32b13740e784ba92df048c4b75193818e3cd609e8f348d171a2c3908182838307043e1519192660a844a54aa181f6032c550518f8796137279ac3a30c5a3cd2871c74b05dd371e6e78dc7076e37026f4c34513d5376623584ba96072c0c6f483bb1bb13f3e7e78d5280ef438c2f080769dfb3c4477e4f0b8456087465e44f989f23c2a6c0c241057236028c6d06f0c9139ce1988256838318ac81a41bd823a1b140ab40eb81d60d5c08e81bd038239ca8c5ca0b05722842075c1e3012a047407551858e8e46128c4c3171406461e37289f113d6279c284866b05723ea609c8fa8a30b1d441768287065943de0a38306a1c7166c03b50dd91c60a9c4ef4137a2e6275203bc13700ee258283dd0f7055e0a9449648eba2ce33e41df8bd880ef438c152813712964614066851b230a07a4368838511d627e418d90dd00ee151483d5185a1c60ac409b88b0a1c704dc4a1501f883e407a475c13721c6461415782a50da207a41c289f911d624b28c2c6d121c607a41c289f9026e23ac87b50e3826e438c15782b11149)) (q (ReplayFast.packedGroup 6 0xbbc8c58e2f236a25ea0e0c3170ad106d6314813b20de1932075c5bb01d62584075896300b60abc0da8ea70da238b41a58e2f01d617142d686e912b224cc85e896512ae14248bd85870cd625440e08688836b03ac2dd89610ba603ac02d8077055e1c740da86d103d20e141b1834b234e171436b85ad0db6258c3fc89591266255c3748de5205a14248bd89510c56405472a895e836b1b442e981e9070a1c741b1805b055e0d2c4fc830901d6258c492893312b6255c8bd8607024a056c4a88aa505721d1439f871f0e8e1d445d1832b036a098c0c0471d80b60abc2e980eb0da227e418485c50b5a258c4ac893312ca45ec2c3901f12a1174e07585bb12c203ac02d82b1116103ae2dd80eb14fa03ac2dd805b00ee174c7538fa70e3a469c36881e7070e0c247178ea7055e17142d686db13ae225c5408a4b22f637942c386e70cd628ec7d582b914e62d8c1628d008e3b45a402d45d38da2174c0f48385069627e418480eb00b60abc4eb899f22f628ec38e80eb0ba601dc44b85c514b2016c15789d70da207a41c285bb0b862a047d383710b0e1cec53984c307560e8c6f9473ba2f61b444fc91a70b863a5c1e88fbb0e751c761b18a4b0c8f0ae417145d380b60ac4075891685c7047409c81df02a21c3409bc74105c503ae2e9813701d50ba633586e51f5504de2dd85c514ae14240c18a3922f6191c09b41838da2079c1c38309027245fa075c5bb0ba626740ef85c514ae2244449807700b61b4418b811d01d627e40c182e914720c8c315813902a21c2c3a3878505de40248ac82b903ee29c45248e45046e094439d42e98da207a41c285bb1122170c2e28c8b13aa1c7403191a92031060e368805b0b8a16ec2e9899d062e03ac0f48385023a22442df85c300ee2994262812f05d2233c090917b06c6060c51c8a4905723212075cb5b122a017c04a80ea85d316ec2e986d103d20e141a589f9061227548d18a6505d23ecc0ab48cf931e040435fc12f0c3e31b22e9c5d30d7e191c8bd80770b763a9c7d386d11c5e27e406685bf0b86016c2b0902107a23ffa323c0770b763a9c7d386d11c5e07a41c289f90b7e170c02d86471d0e30e458c90ee8d7f3efc2e988cf00ee016c65485610da207a41c2836313f20c248d386e90b7e3fcc35f913503ee3ffe7228a891e5d1afe429902d0d7d3fce2b086d103d20e141b189f90612469c37485bf0d561afc89a81f71c8a2a2477046bf8b8a1b5c36d8a3110a61afc6f28a3516c610ec8cf4ca98ac204bc2628ca9023a048c4c64fc98c0637a27dfc8cf0da2174c4fc83090dd2016c2b08fbf0b0e28f44d081392062077c8e64fbf80ee174c36889f90612233c2b085bb1f4e0c8c2e285ad1c16130c7df8e0f0c0a28f480f8a5a9f7f1b440f4838506e201dc4fc91a70b86171436d861d0a5e2d8c74b862507a23eee1288e449f4b047430290e6919f1b442e989f9061207a41c291a71916233c2e1871d0dd2016c15785c500ee3f244e591a90ac21afc4e748cf8b8a016c15785ad13b2272c2c3841f21ad174e02d82b10b8a1b447d281e71d4e0e1c18485d322f63eea2e9c6e900b60abc2dd85c50b5a233c0a9841f0ac2161c30285d29f4b3e9402d82b111ee0c447df4fa580b60abc8bd8fa49f9316ec7f9805b055e047409789cd0c0e328c3558c6c9f771b44716834b1d4e1ba448188f71232142431585871f753efe374805b056223dc46181df023a3efa748c4ef1d213efe09c862b0ad205446f489050e161804302874712320bbc8d58363057223f272ac4f1087e3efc2ff4cafa27201ba598c5f50c22131415d48c584ca331a45dc2911ca91f3636b86d10d660fdc35a475b89e61d6a316c1390c5632ba2e4c1f303e207d47e4458f917623120ffd0d31661054e8c182af0562236202dc58f0b92054c02d807703fd0f2636d82071cda051c146cb55018612ea0ffc5b70b7216d43e681ff0c1e45c20ffc3210da20e0436d86652022079c0e481c70f9a12fc8b886db0c1a17d41b884bb1d723ffc1d741838bee188c29a80252195054e2e485b70b7216d42c7805b00ee1b4436d90d102a627e418e830913e2277c8b889b113ce0f240fc89fb03fe18b482d874c82a7250c86886d113f243442e4858f00b626c44f980631eb60c7418485b906961b5c36885ad13e2277c4f380c7024604e40fc81530e161c3439a87470e360a34176823f056e0ae44f58e2f06920d8c4bb81591406077c2738182a3bb13ec25f51db80d600dc1fe45c98b9227fa6f0c019075d16462c8903096072c0c6f051d987ea2b9a8ebc1231bd1475629185290b8d474e38b8ee6a38b060c3908ec4a30f2d5425d4de9827218ac8c64ddf839212da6ebc4f11d21050e18183010286084a647c16f04b1163e2c789428e2f184436b86d11bad163e50086d11bd207a41c289f90612172402d89ff13be16e41bb89f10a12031c2c789e70272377c753836312ee27ac0ef815b0572323c38b4ddf93be0ddc36889f9061216e450186e513ce18ac09c85ad1bbe461c71791b512ed21060ea80fa8b1f016c4ef85c913fe16e44f880c70a1201dc420883d1dce0ddc2db85b50da237a44fc830903d21b6c6458fd71dfa39fc4f5858f1d4e25dc0ef811d02b647144fd91d182763e222c7c6d11bd227e464585c913fe16e44f8850900ee210441e8ee700b6) (ReplayFast.packedGroup 6 0x267c08e812b18c9191e01280231e323b9a146c34b0b6a16dc36b84c3051a03e4857809307ea0fdc4cf81df023a055c386871b0302056432383490186126238bc0df125204bc38b428d8b6a16dc2dc86d70db607440ea80cb051a0d2238ecd1f04c2333238bc4c518c91af60f28c030351191e75c861c879304743ad42e589de1352166c1c9238d06ce16681b300b60a8c45842cd81d606cc4a541c581be03ac51241b381d6037c51280df00b60a8c48b41838e163b7209ec11d03be1b943028de881bf03ac0c181c51d4a0d8c38e834b0da227e418481b30b6e16e475380df00b601dc36b86db059a0b944c08819103a262c4c2862b05723b9c8ae874d0e921e2c3a9813d1d16264c4ca8b63166211148cf42e5823a0f24120811d05ca191c428885323a5180e1d084ba8793077c2dc8377145e21844318a4102723b9c28480c702a21c2c3a386f9201205640ae8287148e375c17242cd9d4a0d8c753805b054201dc3688c8b105a20bc4b889c91dce0474120871705990cb630885fe85cb04bc2628c74859b04bc62841c5836616e42da818300b6037c15180eb120614240638ea700b60a8c46181df0542234c1bb8317023a0d5c16683630e3a23f4120815b05ca0c6c47b8139057207143ab832a85cb016c638905919890b3675388c306ae04741bb86d70da20e041c2831b038e23dc166871d11fa090415c8c731f6235f2166c8f702720c5c0ef83471da6096404782b71d1213748ae89110e9a05740e241b383063a9c02d80df05420b8c07586d122fa27e4752830906960d8c4ea899d1492322c120815b14720ae48ae90170655060e0c180eb01be0b947ad834b0da227e418481e900ee0f243018e2f0b72016c36b82cd14b628f4526862b0272090415c915d0e9a1d243c5875322b20cb4745832b14ea1af453d81b3171e15a453442cd81d61c7402d80770c0a473c40491cb004a14bc4298863059a1ca2404c1f50a62214443087298c3a3602301c3090b7216d41bb86d706e2180c4d088991136296c51e81df023a3b9c28480c70272054438587470f0a1be48ae915902b2057415b8a7514f60d242228f7309b9180e1bb86e506960c242db85b90b5a1b6c30286031302206440e898b0c563b9c28486490f7a1ed43c587470e5245648ae866913260adc4ca8445204a2db484482ba8c071b5c0ef811d0eb620243018395072640ac446480983e607d488a888a8c071b9408e860503be3b9c3018de90e8228da3adc66909ca05748e246038dca047430281df0c3e04bc6f485d39e6a28ca1e4c6d113f20c247ad81e90b6e016c15080770db6322c4ec882d105e181477383c91c5e1c744e482412396187c66b43c993b21b94302837112e20afc0ef811d20e2174c4e742e580b60a8c15088d30b72240c28480770fbe1f7477389190dca016c36885ad062e0d6430283c911ee18ac3018e2f11fa0ae481a873f05c9180e30283170dca180c46143c98da20c6c1e490008307016c06f82a105c603ac368917d13aa07a44fc8c8b061228e43ad81830a123c1452b475b85c629fc30286e5133a180e0ef86028e8305cc74843c98da21b6c18d82bf070e072418140df87923a9c17180eb00b601dc5118849109625ec2da85b90b6e14d418b8357023a286428480df141604e43a088ef1d4a0d8c8c58ba3026f04dc3a447419d4e25ec08e805b06ae1b5c368809521ba28441b18385038e3b4c1a382c304b2020c006812b1835037e07582e3144616e41e48ea712f6047402d8077109616dc2da88490a6a1b4436d80df11de3a941b1871d0e2e286c097860718a231b413286ab18d5037e50c85091d4e25ec08e8357062e0ab44dd831b040e0e1c1c081c906c60c0c50880c301be04ec6448a1e8d7f31441328c6a879303ac17183c90d7e1d042dc86d113f20c242d68a2712f628643728e2f0a1228441b9866b0eb6282c8c58fa88eb703ac17183c90d7e1d0403b875b0da2322c0f483850db6202440591cb03e24722405c393071e13f405883fa901316dc2da880b10120dc429a8fd71dfa39fa3adc61f0eb6287430391888eb718148c447418da2016c03b897d1f4e38bc38e80b118711afe36883c913f20b8c0758a230e82077c18480eb0d7d1d062db81df02ee1b440f4838513f20c2403b86db19160dc4424884b144e3b9c372811d0c0a0afc8388a1f0ba7051c77e830687930c5c17180eb00ee1b5c36885ad0ba60f243a08a230b7221244258a2712f628645058ee70dca38bc71685090c561d6c508834b202a28823a0c3c90e77077c35fca2714161b9430286038c5604e48d943c980b61b441e486bf0c06079c1c3831b0e81180e02d80770da21b6c40588090e763b9c18d83870702072441f83708793016c03b81df144616d42dc85b711de289c15686e50c0a04744dd907106360f2450f45d381d6174c50d88ef144e282c0f186e50c06475a2e9c0eb00b61b442e9874106360e1c0f3897a8e8326ec15688ee8e7722f4156896c8d7f25f430581e706360e1a2e9c0eb02ee286c08f86070d7d0b8e2e980eb02aa1cec753805b054a25ec3688c8b00b60a94752834b06c627e41848a0b23160b8a39dc0eb00b60abc15289ba8ba703ac02d82a50ba6289238ec57b04ad174e07586d102aa27e418486e900b60a9415789bb144e322c505862b0272181432487b50e8e)))) (q (q (q (ReplayFast.packedGroup 6 0x77c08e86d10dae0c6c1c083871cda0d7c0e382b70f8a23f43a4cf2b09be13621e5c7c5211507ae2d6840d08160e841e58c4a8087010c0f541dd827645147fe40058da2037c5d2862701be1b5c36886db0e920c6c1c0838706960d7c1b681dd038e072418182b70f8a1d2c6ea800512f60aac4ce40059be6001408e8a4914fe3cac3ad84df09b23402002c2ab062e04745138a110c0a00146f6474b9baa230c48b811d0e96137c26c89190eb624423a5c9191e5623f2360c4e70d811d2631380df15de0d2c1af836d116e22d46ea874914720aac50547498b5a0dd4188862b117e22f44d289870dca0ae4335915d0e921d2c3a9879b037e0cba45eca49023a04e418888bc917f0aac4bd82ab117e047430283111422462c55290d522b922fe09c8311142e047445ec2b902b643748ae86c7214e1d2245ac8b5117a283c51f48bd9bd604e41868a1512fe28b415c811d1bda43743aa86c921c522de2d688fb122e22f445988ab114622b445b86e906ea18ac15c866b1bda1d543a9874b0f3a070c5d148bd91ee04e448b862b11f6240445e88c7117e441415c8ca8920304f40ef813923762402096c3110279042601a810902592bbe0c4862701be0a0c775830915de2c0c6ea80df0b5231d2581ceeb06121b441c281dd15de071c3138dd511ee04e4461811d1bae0544385874722ba0adc15c8ed311f92bbe3138ef69077030405f8a188313037c78d81888f330d6c3ad473b8c0a2c0a2b4c1390f3240c40fb87bd1caa08da160c5d10b9e383a0c4c0df0172024c31380df0da23bdc0c4836d07020e14184831b1baa07740e382c10ad11a161558a1a85831a144ce8a39023a04e416081510d861c2c86e8747149239d48ae46858dd20aac4bd82c1141515a636880df06da0e140ee8dd507020c2436b891511ee1ba431581390ad23a2c48242c18272047436b86d11bd20544300870b0d6a1d1c26f915d05ae1a120c4c6271baa062406f80b7014e189c77b831703c60b044ce8a7f023a0d6c3728605027a41c43ad8a3914e229dc18d8c8d09de470a160c6d10db60aac424873b109625ec18d8e37023a0e04160830304f60d7c577883a8313189c0c48ef697ff04745ff41898126375448a88c312321ba40ef811d06b61d6c18b860520e234040c4890d09be139c48291c31bad06261ad81889e0b372c70186451bfd3bde6f989169d230db47484eeb847a08d402480ea9d7331cc01349cf8dbe273c77b82168edb08d4019876c9d2316a47564e8b86da16a427d8eac991b04bc4c781010c3e3232507c2ab141d113e08b844e9cab1c4c7ab4e0b806601aa485c6050c0e242a700c1df023a431a63acc7505561cee39d897a9be728946f5c2ab14f9375e48c88b111ee04f446148b592ce253c15588b49bab252c4b082ab116136061c381c90609202660388091b9535f6261807a9a03244453b82ab144132160d68481034d312e36b86db23291e2e2ce85e08c4f189c06f85a30f152ffe15c8f2a8793260451e83c9146d1e2e2f086278da2322c31389610f16189c6428cd700ca03ac5ff80df0da23a8c13b89631896252a66bc41f12b1312e2b08c4a990b243c06f462781be1b445d2862701be1b4464289f919162a7c1848c74990b29f4313c6d113f2037c3688309174a2ffc2c2878b00ae037c36886271d46322c54f835f06961ba42b08c8502ae04744bd8981130a268409c82b9206232a633591850f69321638986c50f7a40c451e46279d46322c1af8a9f133e28ec5258a81023a0ae43138dec98e71b7c087914a97ff037c3688bff1d4607a41af8281059a31ca63ac99d14fe04f451c43c983be0f22639c6df108230547754c7182de447a60dc30304620c1a60ac08b108130462b09166981b459c1dd8cf8981707d4089862497ff02cc06f4b318aaa0eca58ccb190ba217346064b199816173c60a4aa18bee0b22523c0cf082d0cb636b86db08860cb250ec6d704ea0d1442049cf80a203aa494c43d096d20fe41f8929078e0eec5ff492998220ef46f848cf9c0217442e78e0a908315ec12e483f980e37fc1df8dea9013052c64e40f583ca02bc07a48018aaa0eaa3f9c1c92145171e28b85c68583081c16047ef836e46823f5c1c910811f5e0f982808f171d0406f472982161ca23a0c0b301f9171e28c85c68e53408c29782c881d71b5c36f86d101d51c5e040807f03b51af601d80ba8cd3044c2dac33305890ba602783ae85c718a41d18dd5093d06ce2bd825881ef022c0ed40eb9db2085a06fc05b01be03ac07b82a5129503de06f896100b603ac06f91911fb2037c4b186d100ee06cc0f48c8b13f20c2406f82e30cd238bc2da85b70b7216b436d80b10f1613f407b80f90c3a1af45aa81d50e2e12e440487f3239620043f782e90fd519a606f896500ee03ac06f86d10366322c7ad834b05c60dc437285b90b5a25644a587f90fee254428483771dce18ac3a090bb12be19a43eb8ec485c7037c85e91ce851b049449241c5838e3dba06fc1c505c6037c53e41c59fb207140d980df0e520a32405c493093617d430e4809872a0e3c248478b83ca14bc29891ca8e53079444a889723951c5e8a084c2851b037c8e78a810c12299a0e2c0df00b6071415089d71fb2178403b81b31eb60dc40f480eb0b6a3f5c32380df0e2e1b444fc830919162a8402b8067051a) (ReplayFast.packedGroup 6 0xf4e2b583d29e1718343098a909dd718d437045958b2a3c7a75cc0551d713b1631986609c27384c10b4eb98aba0eba73ad10319d1395631d84b89c570ce47e34cf798b60b6467b48819e920b1a43fc87f1102181c450487f8c12181443f4e1185320a6c06a82149c1f17cc2f886e09c0719dc8db4df3824e04a46534b4b9696076a6f5c6310c5e14d26f4c6290c99378609d91569bb31bcc4fc4dd78dd61ac26eac36f1eb5308e60c82d91845330e8968cc29ba718cc25c4cb199b633b41118cb09b9315d41f14801875620043d6c5590dc11ea61ff8b1f07f51e1e7bc829d0b8a20023b5d033004e329c024829c853f07c414f45d98b561002171c5af0dd215842ec87a90f5a1e1c3b582e29b8f151484285aa809f013c20a4dc18a4e378263fc52305d129ce5398d991b7a119c63f4dbf8a2e14842d5404f8762013c7254db986d63a8a3e5c1e106ba02543e54dab8ae616aa6d1c4fb0d71112e2258b0e9b3f1bc42f24d9d817202c43df4be387222f8a6cdcced1b2b33941dd8ce09b2729dc53f84e5133934064ec84e512e11d666e387591b8a0ed46e44cbd987238aa536c57b14d932a631b91be991f0c448ae4c8d8b663c925b1c63716c513e633984f8990318fc89d4c798aba444a63ac67b1ba5311e1b48fd298873e847cd4c158096449a0bfc55702fd2fbe25d84c297c7155429a4be1801e005c037426b84d635525efc08b067a044c0ba4bdd80220064037473180962d52117c731045d2ef676383fa9607155420786b695df01244c347618f261d82480c90118d929ce5398c8108c231e2539c46508c63672507c55704211f5650787d494db155c536426b985e09ac6664a4d9b962fbc1e38dd0947f362c6c383c517b928b64ea841f1395285e03e905c942b07cc13f4a0f9e1644424d2c5431ad908861108bd5177a088c5e24221934a08b41108cbc934b32cc1128d12930f155c10944af895e1372480c45d1ab51f565e087d51961205e40b8da691f736845f283bf1b69231e4638be31b560f146ca48c7918e0f041e38bde918f2fa41e18d9a917f1fac0e280fb15be0ba245ec8bd17d22f841db8bde917b404c1df83c51b2522d645a8bcc916f37045f683c51b9d22d66a982251971206e14881b2902f2f941e18d968f3b07d475c444f8bfa113a3c5c77519b91dde61c805a8e9b1ddc3a68d9b076a368a3bbcd951b3e0edc6d547759c2233ba3b9c4c50eb7376426147599b8e0f041dd8dbe8eaf0c446f447539b4236d41db8d968e9b0eec1e08d928e9736246da86451b711d261eb84168e8b028c8a8473f9dd2323c769462789021312301c0b307f9174e262843d0985103608b8496830305640c0440b9fce29f21e4c0b305010cbe2a2872285cf181470141bb8dbe15ec12e8c15010e076a0c4c3730c560c3c15c86cb0e9e1d64004cba303760cba002c0df000a1b445d24005800a062406f80090b420db41414207894a05220f5c06b046d05362d187d6801300142dc81890c4e037c36b86d10012258c458892512b2259485e894b107607841ad850906ee07ac1af8381070a071c1a2820706120532103c0e70f161c8c62341eb92ca24941ad86d70da216b436d895702b619ac0f5895106360e1c7c081c703921f0c1818ec50f8a137c26c90ba83d719ac372862b05721e743a98dec829b0ddc284835b0dca1b5c36885ad07020e1418d81c703922544315814d12ba07ac744834512ae056c33582b9215107ae2d686db09760e8432490f91e4905364a886d70b5a05341a2910b12ad05364a886d70b5a0adc7448f9d1eca1d340ae876b12be463c2054009800a16e40c4874b107622d40a68009062e07ac210898a83d7037c00280090e9622d40c485b910760534210860280130624002874b0b7220ec45a814d0da2037c2d686db03d6262c4bd881b102e0ddc17389810636081c1c0838706be072418187c50012461c4c94009862e18a409d800885cf0c5c2dc898b102e206c2d690aa83d70624002874b0b7220ec45a814d062e00143a588b5031216e441d814d0dca078c36880df0b5a1b6c301811d0c0a0d6c83881eb06360e041c3835f03920c0c15b87c505ce1d1439f876b0ea210346f683a1211629120f5c0050e9622d40c485b91076053437280df03c6180c08e860520e20d6c09e83c9146a174c0f587770eea1c3c38d8e0101c6055a2e9c439025e187c2e946038dca078c36886d7023a18141ad90710eb6294c52a813d14620c6c1c083871cda0d7c0e382b70f8a1d24520414d83c616e44cf8a590c0610840a64603823a037c36b86d10db60c241868381070e28ec1af81c70392292c18182b70f8a3cac26f84e509b229e20a6c5b914b2142436880df06b604740f186db029a0c6c1c0838706be0724525830302b619ac86e82b70f8a0cbc09d8f2b0eae29cc272876b03d629e20a6c5b914b2142408e81e301be1b5c3688a3b02724374525835f070a071c0e48345056e3a24301870b029a038c62146038b5a1b6c3a387731f3a10343018a72916b037c2dc8a811342296c18b8509116a047418b81e30dae1b4451e813921ba29341af8385038e0d1415b91b8916b296c28489a10da2047436d831b040e0e041c3835f0392293418190dd0f8a04ec8cc8a748e97037c31389171232230c3728317023a18141ad81df0eb641c4488890d1bae)) (q (ReplayFast.packedGroup 6 0x1372046c0890dae137484b82e50d1a1f0c27483a708d204242138029162a21f421284f512322264046487d81120b942dc868d08d213d453f47c388d2141c27a8a748d1b04243048b14811b05b40b881c70722114c01380ad1d3a015c1cf808d16cd15be20a84170dae3dfa234c4d509ae1b5c7c542e58a122c5408482e50add10fe0b98f2285cb04242138029162a13d422984688213022428485070d1a04241728a5314a2296c21c84f121390b96283843f02121a3404480290f8612f417247c390f621f453486770ce62a44222876389ea1352172c0290112042434684c522860b94725841503a20e4426b867709e22262172c1092286131404486d705c9042604484270a1214142838a6f14aa298c20c84bd12be29e408487c313a2392c0028b328d1b2c5428287630d1a298c25e860514f11f0e282850914aa072c0678911084a017c53b8a9b061239ba346c763162a14243468a51097a181452c468d805202243b1868d1c9610540e88391094219dc26b879589de21ea346c0890ec61b5c346843905c91a362dc86d70db600a404487630d8e1b0c43d887d14ca2a442128445120a312c26a909709ba17fc06783a709be26340e3817102e60adc3ce8a431bda02b41aa87511d3a1f0c1cf868d0b0a0ff23c9c44515211d8e283843f94be141c044850914a6106450f850514de109c014843f1c96105406780d301ae24341d884250a4229c42778eff1f1e291412e85dd1642168c12089fa887f141c441850914a6141453788850dae2a4421f82e48cef105472584a1074a074423884dc89d3312c20a44718cee19ec29a40898a12141c23883d714a611c41eb8089084e00a458a8ba708d2109c229843909d22e62234c50908d22942238c089084e2e9c238818f098a114c2748b99094211ac2a1cb7d076a2d9a274c427162a13a479a8bab0df60f9c1f7876316ce2b142a18eb68213018c0844589819e106a238c089031e109c0148b150a0a12f45318469974e1184232819996ce40e456d418f8a0a141c53740898a0a141c0448a6f0a12141c1eb8a5282130c6454d408981120f942138b66811b119c22d8ad502122a8a044c4690b1211c40cc8089011a0f8c0e881cf072600a458a87950836129c1d2818f09021e4a0c7c5051116140c5318a8b08ce116c0c78ad4833316241c98029162a142428285030392072c4458a5508d21e5420d84a7074a2a74531846708b62b540cc8a8a953b162428283c3084e12f44af8a79062e2a6e36481b903861b0c72f4a8b8a023a8426247958db6103c25d4469884e12841da8b7c811316243ca8469094a12841c98b150a0a140c0ed80891116298c2338503076a0f0c5668a9b021a3dc23cac7950b12109c58a8a8b08b62e62545c4810a0a298a3cacb150a860fb4580845b1e6a1bec3b18e65073200bc5594793884e2c545cc8adb08b63cd437d90808f230f0c556477d819e3b0a2c4cb150a1213d41eb84ef14a215be3048a5a82670034099447187ba142428283d914a9109e55e842708e200a423e839f078e2a2a213c58916120f1c0148b15084e114c232839f0f25109e58a856f0b961e542848f570f221df421380dd15162a6601b8f408b131e542388b150ade0f042e5853b16ca13a43418b5d0b122d5c1e38a9d15311e563ca8471162a15bc1e0802907760f1c5a98b7b153613a4582839e8f2b11c41e0802907760f1c5a98a9b08fa0e7a238cb150ade0f042388b610f2a2e742748b928f2b11c42b78029162a0f1c5538b93073e0f942298b851e6a390c1e6447187822d842388ac10f2a0fcc5ce4795962a15bc1e08b610b9614ec341858907d22e12238cb150ade0f045b085cb005214241e38aa7073e114c2388b9d1eae1e443be8795084d2af61e08af095730eec5a9456f878215bc5784ab7878e2a6254ec5050a0e128483f83d714dd2a1601a8f408f2b039c597456f80522c542828b1107ea0fc41f3856f15822e745c28f250ee21bec3ca83c7154e0e7c22984eb1e6a05ec5c9847915ad15be014856f08a60e7c58a8a8508ca0f1c3c94a85878e2aaa2b7c029162a15bc1cf8a9d078e2a1254ec39f156e3c941e38a9c956f0e7c3b88795078e2aac1cf850509d605ec3c9d039150d15be282848508d615bc3c08f35157e2e5c5c08ad51e4a05ec3b8879509d515be28485050ede1e4c2b78ac3157a2acc27583cf00fa05f403a8ab7157209dc7ed8ab108323bfc52a456f8f261dbc2828f2517123c7c5684537807638ea178c5750a6901f6284850500fa15bc1784029962a00a429b8547162114de586853707760f1c2e58b7315ea2be41e685890ee21bec3048f348b1315ac1e68e410b112dce1e383bb1ee62bd2582c46b16e52bd628b8a8b15ea2c148298b009ee713a41f28b089edf14242838a53132216e48174f6588220ba2014c02916293c9628485051e493d5e2828f569e6b141428385eb086100a628f851d0a6e145c28285030a0e2bc41e183c1076a2ab45d08b7d0d6e43d4025905109422e6422d85eb08621bec3b18f6f019e0e647328029005e2b6c5628f651e693dbe035802907312b3e0798ade89d3141428385eb08ae13a4567843089d31414341845709d1021604280269ecb1c5c0798e0a9eaf1a0c2744f35804e03cc72743cd8a1214142b583cc9e4b01e41e74f1f82f613aa78cc6ef0701) (ReplayFast.packedGroup 6 0x19da03ec07500520f641f0847f0cf6151472b8a6507ae00a42a2854909be180436381bf037213dc27a83fd131a29a4049835b00f90f8652182f10cf6104c1ec80750a061e541f04413872a0e4c1c884e887c32a443e1868d08e214d41f08e4b08261b8233dc3d900ea11a6014850514c6122423f890c87b30bc401485050a0611a4446888b0cf60f641d2840f1c1e1c5452180888e2b00a4178850508d21b0c364807514c618040dc81c3090612f44af8a79095a015c360c31722790f66282807508d2298c17880290c021b240dc81c30d861fd451b83d90c1e17d453c810912be0c3c24184cd22790f6617884690a0a01d453186c10cf6222c44680291522106c0ea83d90a6a18ec8068e548d8300a42a483cc8cf71414234888b111a0bc401486c10cf60b9420a85f5152119ee234850500ea298c01486010d9206e40e186c30cf6183c53c895f062e463489e811d00ae017c4ca8907122119ee23486c10a0a222c4468a910cf51b0601485490e9119ee234850505e20e94445888d0052392c0678911084a29dc36085350b26395a234c2f100ea00a41eb84690ade0e542fa8439074a128443d87151f1a19ec23885430e9315141fc4715805216f42a1890c8bd30f5c7c642f185e201d42838a5f0a0a141c53783d70a0a141c537802908d211b423b890c85e3141c03a8a5f0a0a13bc53741858be617d45c1407d830a3aea03ac07d0c86114c014861f0a0a141c03a8a6f005213d4282850714de19cc22983d71d9e17d4234407d80ea141c4ae8075132214142838a6f005201f44c981230bd229d4696906705e117a628380750052264403e89930a0a29bc2f48351148a19f43ae45e98d02141c03a80291322048c03e89930a0a29bc22985e90c4617cc3ae45e98052141c2a485451ede29c42f48b6915ba2d4483381a3173611545d445e98b9e172c599407d8a0e047c0bb84530c021b1c0df81b90d8604bc178807d14e90bc62838883110a141453785030ce63c2c77586e1146a194c1868aca80fb0d6c178407580ea033c03e85e900521414281888d1116244453c8633084a29dc2dc8e0f0dc217742a285730a6a0e941e683e7082917a6282807d00ea033c48884530052109453b85b90bd21b062a285dc8bd3140c0148505019e24442128a770b72383c3218e9f0c3513361e183bd16a512b62f4879116cd104e36a84ad033101f603e807503a2360c28180291c1e114c209861b098a287a209c07d07ae10541d2839100ea140c0148e0f01ae033c0ea81cb08a618cc370867b0a861b0425b84cd07f6382c22d407d80ea075422980290db617042de841309760e542fa8543079901d603e8e3100ea01f43a484a100521c54207846909ea3aca38ac07d0dae01d43a484a1081e13740e380290d83196c1c345e987822ada267c31122790bc62738f850d8101f6229807d05e2392c26784168a87152471d80110a69133e1c885b90b7a00a4282888b14ee2f8c21285490a8a24441fe83f90c0602c44fe89950a023c2c3568a7906ae15845a742f180fa12bc03a84530052133c17884a1079912be2e083a508350f362a183c115710bc6229807500fa131401485050cb6257c44583cd08360e9426782f10bba29dc2128911086e0c341898a371916274221bcb4d07822d0a1e6c5c1081e133c8458759061a28da03ec0750052141428185f700fa43a432d8e6d12be28dc1868b4d1c1e0eec2078b4680fb01d420c8e4b0b72141403e8a76820b00a42fa85f70bd20f3203ec0290bea17dc2f483cd0b960f042e883c70e2a10dc59c807d020910de2fa851b08a640ec71d83f1154600f45558459150d0416282850716ae2d7455d8105086e390c792407d8a0a141c25783f516ae2d7458d8105086e390c03e471596d240ec55744af9aee2cd21e6c5050a0e2e2c59f8b99020a10dc3c0876f079a01f47928bab164235dc5624075805214242828507095e2a2c36d85bd0b8a1c542f485f70bea042425b840f039e2e145c98b3b020a10dc3c0876f00fa0f3c7928b1d00ea2b0450e83888e2b1b6c2de845300521c5448685491c7600445f14a8b88a600a42818e4b0836383c1d2890d099f0e4c2a48e3b00220222178c3930a8a0bc2257ce31148600a426785f50db606dc2de85c1095e14d2521c029143f1524486cb6107822e8243ec3c11755133e36d8109096e103c21344af8dae133c0e783d7095e105a267c0110b8a16e42de86d70db6114c01484b9096e103c71d875d1122212440c84250fba21f456f84cf02e60fec1fc8861016620f42d58353054a1aac591487d8a62114c01481c71b06188a3e1c5230a4e0e94346479382da009a1eec63b057711c415d853507ba1352222cb77077a2a9a15dc4450c6e0aea346ca91082a106c1f081d51caa14d222dcb6107862a9a213c1cf03aa2a3c26e419983a2104426e4109896a12cc0ea86db083502361888e5c805300a42138ba081130f6429a40298a1214142838089011a29bc52a80290942105452385b91222109453b40298212109c0148b1508a62e6422d845f03310b9620a84170db6075425d408d85ca022401485070d1a02341ca87c310fa29d444c879290fb0b94044887d09ea15ba43ec08d0212114c82547c38a0e392c20a81d10942360c53a408d8d1a0b9404480290f8613a41c8808d1c9619dc0e888990ce6))) (q (q (ReplayFast.packedGroup 6 0x12f428b8523073e1bcc5f081e913f23a4c32d82c908e63f3c43e83c122cd11ce8b789d48767433c02586f303d201bc87d8ff5070a00dc60182cd15be0ecc83f83af16aa197c48385170a461b8434a862301c211ca543c6f10bca29de2dc873094e333dc69b4a6f91a60aac4dd45738ae215cc370492d925a0aac45247f38fe60e12533c5f50c4529662d385990a692956280843694a70a3c7aa8ab083ff07fc7d6447388e610da522c6cf070d290e6f285350aee0a6a493c98f024a249a51bc5710aee3b7a51ac51920d1287e715837b0dc128763198928937f1b6c3688664934b1834309853493270dac76049919abe19146b1445b8de6116a4b9c0091491257e719829c92bb1b4476f4913937e0aac46b490d8dde423a1d9c5590c660eca10fcd6b043e32fa483c633096d22b614e8e53115701dc7d347958aee1e52445c2771fb5220e63482d519fd21f665b821f1a651b1e29486c690f7087c61b47f383960a723e1ccb3043e344a3dbc6cf1bbd1ed62dd80048f2f1b3c36d85e48f2b2ac412b808705391e4e2bb82790b551e2609d87891bc11e462dc8b308f03033414e4761819e16e472547498aee09e454447158696274c76b8cee8ddb1bb44648063114d1bb6030805f12551b2631f90f68d8f092c75f46c384020a72360c13920e6323a34fc35b1f5d0f2e1e58e6c8d1b1e5c30e46898912467233dc2d1169519de1b683848c93112c70744418a1a3d2a195c15b065505b60b6844109ad186e72781308bbf1bd41c045b38cea3ab2281c36d1e3113e616c8cf089eb07a478744e98dea27e2245cac909162c5a267ca0f0bc913362dd8f36895b145c291862280130d4400440f784aa021c07b4469856607e4231c0bf0b620a2c79480ee88b70c7431a8664888b113c845443787f6372420141b7836e12dc0ed810d204510d629e89a4853f07cc14f413f827e452c213c6350605104e0b281a687c30074006812a87bb16cc8c943d981f22d6a1e6c499097d0bc61e28b0e85771854489426991560ae445641c38bd610d20dfc935023a25ca004c30f057218ac33580090f6a44120ccc6f50bbd00263a387510011061663c80d91d71053e02f814e82e3185c3078534820b170c37040b583ca02bc0d640899dce1792042c5f508ee186a03ec1710f2501d60198084805302d4283850900ea294c01486010d9206e40e186c31d720224486807d097a256452c84ad00ae44f41848311190228c203ec089121a00a403e8657098901f603a80b50112142425686b70a461cc42838a53121a129c03e850514aa00a428181050c3619cc3704105816a01d40448509121a3ae42838a530052196c640843712b20c34518408980fa041471d839f007603f403a80b500fa041471d800b075e148c5aa803b0052142452880891316240c5ad81990bba0fc42cf85a314b627c427380951585041603a850900fa21c4437850714a6141452a80290906122421c839d0576310c31d81cf01c102d603e850900ea21c4437850714a6141452a8029016a2434222839f1c6a12241ee8ff6816b01d4284850714a600a430086c90372070c3618959016a296426284830fea13342678a30816b01d42848089131601f42838a53005212f452883cd023e40ec71d803d159a0ef4543408980ea14242828a5509ee01d4284850514aa05a4437850714a600a404480b509060e7462140b580ea14242828a550a0e294c03e8089020a05a471d803d016904160b483e90076135c21c8e3a8113022420185070a1201d4529886f0052141452a807d02d202d408281e7035904160c281690d56065c30e86231cf612f462140b583ce06a2044c075011216141fc85070a12294c437850514aa21c463a80a5016a38e405c8503020a19f48128b8f088e29440df8b0915e2118c56341bf816a02e40528d9d033e329c8cb8fee820b14244f881770a0a3b1c5848af115ca09a4576819f158e118c01884eb0ec21cca044c02900ea14242828a55030a05a403e850714a602241f784f909ae10e4311408990fa2da203ec0290a92145c03a83cd0d6e12b203ac105148601d4044807d00523e4434f84ef0c45066637886ed0c35041604480750052195c7c8869f1d6502262828089020a0c5c4af418f83d20dfa082c0750a0a04143778a7a820b041403a85050dea29dc21285871222243c4fe4105811204143db87a700ea00a430086c70a0a1b0c37a8a77084a2444377890f14f627f45a0868906ba2652082c0290c021b243618648811301d40c7807d0da200a4282888d111629e432b86f114ee290c2128911019e12bc0448e4a80fb01f401485f50a6214bc28d80750da21b3c282850714de041425b8e61039e07240ea8141146e257c72583db1c7206640df86110c1e39ec53d8a79025a26520dfc5050a06298c5c98aa7073e3dc45b0845d15ad0666282805700be116c48883e90fe5041603e80750052195c082810989061312082c50500521b240dc81c30d8612b402b8a790c021b044af407d805217d403a86d10d9a0f5c20a81991c9501d6014807505e20f6403e85f30bea17c4084841905ca11a42138199096e392c23f85b914ca109408289050ac21594533901d13990426014807d0bea0f6417880750a0a140c1eb8a6308fe383c207810880fb0f641788075005219ec20983e108fe21ec03e8a9107ae) (ReplayFast.packedGroup 6 0x6961c78395034a2b52417c51d100e14bc30e8d2b0c0a225a403c0210a5603d412c834b06b60d641a88807106e3fbc3668e2e8d87033436144f389e62b2a412c391072a18a43158af08fe3030405f87f09047432c76846778dde19da40ac41516b5204e1bb880f81ea212a401c28305020d7c12e47ff8b5e16c43f8c87115a2212a3f6c6f31c591f966b08ce88ec718d4180468b82ce0d021dac68b071e0e443b183b51bb51d8e3458391071e37c41e08dda8d170e3c69845d99a6234ec1da8d4e8aa71bcc75144c18036004c03744098de60e021b9c4970d5a124a021c55300850da66498de719561174704421b843632c21aac0210a563d441b48167016a096209ec15b06aa19ac3454121816609f207ac76314e603d401280130bb204ac090881d03d20e14297851d0de6187478b813d1136225c46d87f8827b0d6c1a7886c8243004c2ec81e90036149409090111d260854722827500de3a1a090c013004a04ac29785d91e2e0b2c568851d071e0e441ca861d024221cc41188a110d21ffc1b9815b03be0474204885705722ffc18681391906137c24c813c88132b44439852f0a3a18741c883952116456c443413d8a1214bc28e861d072621fc64c84091f110486297851d0c3a0d2c00980250256176478b8391072a204c09e88150fca203c090908b098104f643f852f0a3a187478b8391072a1fb4436885d0fe21b94092831703be41c409e908b10bd1fb629780251e2e0b2c412882f0fda200a417c15b03be047464382b9109e216c33586e50d1520960ad83730a5e009478b82cb15a20e441c98395211633e4412831703be047464c8ae1105e21d4444840923a120be08e81df062e056c33586e50d1641c443b4825871e29c41ca890112b5204e3fc852f0a3a1874009802502560e3c1ca849909be0d2c2ec8f1700360c5c4178e8700ae01bc8bd880f023a04f40ab815b0e1a1c6c7e2480f90262094004880e905f02cc2ecc1e9105e40448bd884d105e45ec06685d9053a08c456d484d80260094095852f0a3a187416481e91cde224c6088896905f006c06685d9053a149410a8aa307220e54845838f002642d46be45d98036004c4178e8700de07a436883850bb2033400986df109a179c198851d0a5e0e3c1c8901115db18744aeca7119f20edc8b3482f83d21764148882f2022037c1c783910e9920be00d90fb0faa20ba2ecc013019a006c14b85d90f662a8c06f806f15d917660f486d113f20e3c1c885d8909b07a4010852b06e2096c4ae83848ec703d453987631d4a0d8c010852b153e096c76f86df019a3cb437789f903d200941c78525072205d40ed90f30bb3404411880df117914ce25f9095097503d653981e5019a14bc012851d004214ac1c783951d4e2c2456580f520362c141648533158e404412d861d1cd23b7c36880df1c5a17644264b0581ea2c245658ea70a5e1474010852b071e0e548bd8aa30c3a2c141b0825b1cd23b7c2ec80df109b126443f884c960b033401080f52036079400d852b0a4a0e141bf86d121223b7c563825a81eb033400d8525002603d4582917b00dd2c260668ec3161245ec0f280cd00360084295852520362c3476f825b06c22b1c848837e961b079436d86d10dbe1b5c4fc8e2d05f2064c7774b09819a14bc01280210a5614941648b0520362b1c12d8edf0da227e471683d1034a3a1a582c0cd1b7203d44c986d107a20a72563c361158d1d9e0f1805d0ecd2c0617d821495f3079c808472582720dd43928fc495eb0e441ca813902762bc6429908b110929ce00d838f00260e440358ae690f3225c37488928fdb00243f645d98a3a14ac1c7839306d6067c2ec436f83ce0dbc768484d871e0e4c1ca8a731b4a36f46d884c910f104f642687f110d204f44364aed871e0e4445e4ae58d9a0e1256ec393072a427256dc52f004a14740098391059204ac11e83210c3a23aa56bc6ef06c646f47694ad5833e1262345c1250c121a2a3b1c393072a19cc3b14ad18b8a0e441c980d908392b362dc8414959705a47d04ac981b21aea563ce1b1c592b1686187c5022604d2561c31d07012b0618e8635060607247494abf8c0a25e255ed1631a452aee7198f9e9573012c87d4ab7995a459c1e08a7095672acc63682d718a92ace16a82e11a052abe27d8498955b3e7c5aa829c8d2f1a8c34b86e095570fac7254aa78a8a290a551c1e91d252a7663482df1ad90e86038804b21f63b841d08070867726f419d8eb095370d9477a4a6f94de27523b4c4a109310ece2ac863f20a10e861d983a10ed2037c54d82a1055e3cdc5114a9b93be0aa479b89fe951f033c545c1e901f11da61d983a101be3cdc54543a195360ecc63c8a9d121e275c5f090cf0096015c1d0907f16aa272c3b489d50dea2a3c4fc47698ac2107c3b44a9d98f20ecc54f81e91536012c5ee8be1219e015c1c8821b05520c24487907f16aa2a3c4b08a7d14fe159c3728e75098a472c7d2899c8ed31da46464a8f8dea3d6c1af8a8e9537012c1d989bb121e28942b38a9f075e148c28b8a27144a18743028d6c951f0c8c57186c8951727544dd82a5136125b6152896c950f27ac00489e690fb1bac33086650c2a12fa3e1c5590c66414210dc21b0f8521ee0258ffa88e721ec60e43b3950e012c1d980cf03d232ba1d9c04b07663b3463c907f075e)) (q (ReplayFast.packedGroup 6 0x3cc2394c0131ee11c960098ee68d97004c75f46c980263a82360c0131d3119be009866e8d1f004c71b468b802638e2312c0130c49009e00980268a6b004c29a467d89fa3ee2316c72f223117266668263185d15a66118c3a8a231a0c288456385220a043bb44f989f23362297c21903e22f743ea4507964e2f52282c3fb09aa11ac3d444ff9fca08645ee443789b210da27ac6f509e907ae21d81ea870712f450e435d8de62b0a1a9c4ef1c05006e041801a86a300a457e434180260a140c48ca686330c442b44301861e18b217fc1f50e5107ae2918c88834b2fec592415984ea448a090c557139d00861888edc803f033c725401980423a9c00f4011803207c400881ea803f007c01085a9142a007e00f8cdd03ea07cc0108ee90d15007e00f883d04c2048200fc01f107a13fc010401f82b2097c0fa81f300423ba40c4801f0022069405d87db0d820a8c61e415980423a940ac41a59d4a00820acc25f003e004405d881906a614ba090c18903e207cc66e8cc7050e32d2010c18903ea008c0f881f30022008409082ff06020564413884703f20c640d288050d960d6c08e812b18dd0c66010812102b2062418082ff104e07e40fa81f1106a19f415c8d7486030d0428f852d00423d6c09085ab03ea07cc18c81a50602203442c883306ba20ba18cc51f0a5a00847ad81210b560d440c483410b620bfc010812106ee07d40f886c902b2209c42387e7106a20e4373866b0a0e0e0c42286290f361ee42b183191bd10e0e0fa81f10e9d05661a0851f0a5a00847ad81210b5605621a0c2ff0a3e14b40108f5b024216ac0c481f31062210c150878a860307d40f881f306860d0436a915e85ff147c29680211eb604842d581e90a6207d40f982ff203a0e14366861d068619f41a8850507060c02282c51f0a5a00847ad81210b56227c0ac884687070e0c058852e87072114004883482b306240f9815886a306240f9885510660566152878a804300842e482ff10a10086010853103ea147c70b84090c3900862e483210a3e14c430e8189050a07d4011801f03e600440108ab30256069433e80b920e900862e488990642147c298861d004206240ac82ab03ea07cc18081a506a218146c8435183ea36144334301804600440958d2b0c0a20843fe8183823a31620acc3510fc61814695402183061f840c480bf03ea07cc0c187fb113a078c0048865004206941a0888f103e056428284e506b61c920c1c1f5004600447a3818302562acc695868f0c0a211217fc1f503e20c6c18082ff0d9e07241c14763864210223a7c31d0ec51b2e298851f0a5a149c3f446c1902202543ed435183ea07cc1a8835b0fb606943ec45c9905a006400880690b91060e0f981828d1f097c00f80111e8e02ec297468b8d1620d41ab88108d170d341a788048cfb19f41a88359106919f6423834d10d517260f887d48a130a5c194c6d1053f072c1c3418990920a7c437868b105a1a3c44885af0a1207d40f881f3234e40cc14b87dd0cfa1b6c36886d7017a07440e585c9069221444308375070a40441a587f7112a078c3748189057235fc19486c08d1f07c40f987c68d1721240f881f30f8e21248d388910fba0acc672867d8fba212414f842310dd19b667d8d0b05a2318214fc0d90b8a0a7a2f1c8c51a5114be0f98cdd0a57309c1318cc68a3b047402e815689ff07cc2d4827e824307cc09041738682071c5728342804305cc01044f38026033c0a3863f18362b7c605808101f1138e19080708983089465d43b5897a374a1cac6510cae1b821c9c6db0da2197a036c03700d90e4627184e714f50e3e2dc8d9e804307d40f9867d0691004e009802086ab0c8428141b983ca3212010c38f07222b9a00dc2751c55004e010801b0026130480e806a8307168c13f415f80b61d320aece49142d054636b86b4818f18d41824021804213141da408d8dd21584046402589561902010c897037200841c88395104a221484588530ff20c440c180c710f2224c3ff8025103a054438987bd234905463fc81df07220e548458f7d10a5009642984f3111a141440988250a5e00941648c4710c619b415c86cb0e9e323a063c0c703be1472063c3930ec221c4188813909e62234282881302a21d1c80481f71dda212c06386f902ba057c40e886309fe0d520a8c70b02a2047428ecdd51039060e3fc8391072a422c4298311027213cc44687df03c6060c3ef87f10a0a204c3a386f90a3a2e8c0af82b7188e218a292c0050829147640e88130fbe05743f886f889e713c456e41fb8dde27e20dcd13f076906961b0868a8043008444d40f5998a336a010c7f9034a2074010880f112e1b9407a837709e614942d8851d0372209444681fb220914960f3836b1e8a224a28ec8970c0a1b9407a852f0a3a187427e838f072a126408d882515ea46320d2c52f0a3a187444b8013004a05dc095811d0c0a31b207ac897062e1fe2010c52f0a3a14ac2929171112e1b9441b8309071e14bc28e861d072a004c01281a50256126426f88070c0a00842c2868f0f921ee441291048043147441b852f0c3a00841bd8d6f109a178c06f8cf0804306940108013100e14ac07a8259197a02ec6948f5b109b161c44948378a5e147430e88970ff20c5c3028d16905f161c69441a5905e14bc28e861d034a0e3c1c984fd07f5) (ReplayFast.packedGroup 6 0x43842358485186a3bc46188c1902fa2212443c25f0a56208468e857704ae3f6c043800d01f2347c0f2888707820eec68c8abd1a36151c71d83f1207611ac2428a770b3e349476a8d2b1a4231646cf90bb099204744cc86051335221e68f85d10a56097c7ed808701f207944108d1d184e0f0468c8abd0a8e0e7c1f890e108d612146928ef11a4231640bd88858992265a295c52b04c209b460f487990f21c766bb83f50e3a22141e08d2704c2334a442cd1904c2332243cc87f10f222041368c2f078e2eb2440cd1f078e2f1a43fcd2704da30da43cc25f10f209841368873183d21e668f887787820eec68c8a991a3521d6243861e90e7399c7ed487185be34aa436c3bb1a3521ae217821690d342b433185450fcd219e085802690cb01148b548638a9211dc533486190c2048c09288a290c322bc08e88c090bf19bc358485d85be33c242dc5df1cde399c1ea48598a520b1a1eec93b127224f41ee8940884310844714857986a3fe467540a7814e0ffc047828090a711c426a4837808e20dc035484f82ea076a210c42113e121360518624908b097c65e88451d8d212e228806a90932fe467248478b923392422d02521891dbe3b78a5a8f47143c164476f883e29fa393c41f131515f62be83e28ad711c426d45158ce605d21c5c5eb0f45001e29f856b071613242f587270a2a1dbc37d800687bf0f7c26b484381f2300c08c87c8907305ac013483781660b3241ac8d30842272a258c4b11ed520ce3a68731118d20961f78760903b207462c480793aa107c4698589139505be128816f1e7a0a6a028c051009a076a400c03505e11f6e33a83630d691efe63c9057063e39b2215ce930de63fd42158e2b07091eee17d82f90db21ec604581da8f5b18d48ba479f83ce059c1b081a68eef09dc739472b81e603c40e981da8e532b04289850f100d1c5e36d8559003e0eba000c00110491c2600087ac872b00041ca46e18002220236ec00114a515ce00085728d2f000434b46d98002287a30dc0010c3503de00080f6836f00040db41058002041209fc001027d1b4e0008ae28d93000438b467b8002383a2f3c001100117760008e128a270004775450f80023d22286c0011fc1142e0008ff0891700043bb411180020442244c0010e5111460008708889700043df442f80023b62215c0010f6110a600086c887b300043dd42f18002179a112c0011c9d088e00086e083b700040ed41d986122ca41218bc083af07943ed411f823e1d5a0e9c0010316179a0e6c001104a0eba0e1c00103e21a4434e85971db214d2000c001161e0eec57f4001952e0004585850d0a1e2bdc8678b0f151a0f14579842b08fa145c217414b891240da08dc5450385031683f855e8137002c7c9404389022fd2000c1cd0002122c41a40018002046c18680c50136120c08d8b0f0896088c00085130296114c579853d0ebe1cac0218af7219e2a3204dc001013617745498b0e8237026c08d8b45161e0f1454a83b703a5046e04d80c50da6143436e86d9090642e2000c1d70236026c5468aeb15e6076458b83d9156a0b7c00041d9a0762c1a0ebcb0f02361e7a0e9d0cf1691046e08d8513039b073428684c3160d073604d80c50da61b7483586608237026c06286d30dba046c11282f1039a41e433041cd823608941788451039a075c04d81d90a1a074c261867b16790bc6062883505e22d7c2418b94844b015c04d811b161e031436986dd085220d422582250a16132441988370cca0f142418af2906f2c3c28684c321820efc5bc4833818a0bc45ac84831065142e04d844b03ee142c11d8930906b026c06284df0da6143436e86610986125236fce490efe153236cc09b03a607640eb81cd169517760ec81d7039a074c41a456d806a04aa04dc09b0a1a2c1c32d84c287a713244cd41c38aee1aac13b85aa800f0f4c00381c28a8315b473e448b88a2122a1eccb17161e137c36f86d90da60fd457f86b10bba20e4589409b961e2c5c04d8b0f09be1b64369854107b20fd43588843108a2e442e68836908b0fd436986d909be1ac442181d9039a143c5ad85d101f6433c42283bb16fd211636986d909be1ac441b4843965a2cdc41cc5cb106f1a0c53f43d98a8207640e6850f07b22bfa29ec53d00620e6241acb4b1552052c56c482f823a26322ebc82f14a116be06085af0b0e175a062c0c5160d20ce5c384c9172920c62c9859b0a6920be2118a64905b0c24274482784ea066c039452f846a01c221fc43f028212d2008c0110a5e20b2412c05316551f2e27287ca9043023c2c08258903b34ac16c8cf49033035c013481398f2204620c8eb8887f12cc5d7863705910fb681283ed087d203e1e58eb91901203636d86d10cc111e601e810d08f204c2403c57f0a691eb62aa87ac900b110c2fb81188027004c52147ff80262a9a3fec01313491fe60098a588fef004c7d146c780261b1a0b8c01302e1150e009854280eb004c03a4471802611c203ec01300f9104e00984128113004c044476b80261daa3f8c0131be51fa60098f5882cb004c0b247e7802637aa3f1c0131e15165600985948f3b004c3ce474580261d123f0c0131eb91f7e0098c708fbb004c54847db8026472a3ecc01316d9092600982488f93004c81147b980263dd23cdc0131fd11dde0098e8c8e9f004c6f2472f8026))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97c06f8b9f046e22bc14d86d9017600ec1bc8371066e076c0298ae68203221c63240258642097c06f8f5300ee0de412983df050a062401281751d4e04042e4848508fa06a41ce816482eb08dc1ef802518720a3c102832104be037c7a9807706f245ec129890102ea120c242847d09e223ac00e808b111d23ae7bc825f01be01dc1bd86d90c82143c47544f19872097c19080df00ee0de4278808f0116076c87a86bb12172d6c88d44f186f20dec71586d90d6212ac446837082eb0f7c2e48025846e081412f832101be45ec1ef8077173e05d40c88361004a19620bac25f0642037c5cf807704a608dc05d800f007613c426983790642006c14786d90986128c255817489e30c84262417583b60cdc1b881751d8e13c426a490986c206441bc828f0db22a240ed85291c99040630f81011c492406443812f09ed00961bc828f0db22a240ed85290049058e0e5816291b70a140c485c30b7e05c41c948af81b20a3c5ad8bf88fff0f542288e0a84a73a5c032806707be097c8bd901d03d2037c3c0820507a227e43778ee104be037c76f80cd050a062403b8b9f0f2a1fa444d825306e11e5626188cf12a6343a32cc7af1d7205822e4cf2f0b1a0f148928e3e89ef30641388c6a8917194c32c822287bf0a140c4825f07be45ec2458795046a0d6410282031c1617242bb828f0ffe097c70585c900ee399c0358ab1006a00dc19884f70de63b1445744f7a26213dc685479589160f7c03b825f04620c847cf80df1ea601ac14c8795006a00dc1b183311b7e438435b854512b9122e8bd83df050a062403b825f019a28dc0338065203a07a406f87811dbe08141e887ff070e1a9487085471d523b7c51b80cd173e122c3a4889b066222be7bc895c8e3b069445144f79a0e0f0468943df80ee097c11b823d040a0804101832106f60de406f8e9707be151c1fa84f70f5e181a27bc285031215dc87085350d320d8c22088ae87bf097c03b823d0642037c1bc837b046e080c100820509a60a3c38e83df06c63b1c1e943df84be01dc2698899051e076c2bb80df0b56146c1ef82230c8212ac46243df91320ce47158eaf06e222bc006801d09ee06a41ef84390261134e3d784d2918b2f446af83c51a611e563ca8298918315dc29a45c98f5e2d6c2e448af851e226455881db003a0522451ccd304c630da450cc3304c6333a303cb5b108d0406303810112120ac4535410192160ac408046078c12181c48f82b11505226e142818904b61a2c4464899866e022c558488d866e076a443c861056222164c7892712b521fe34c86a5044512c673684c280a7014c25840db810e036a43bc1cf0fbe03da408c6250f9202423b4c76909891b761fa83ef003e134a2f1c5d317dd0fb63f3866087a7392c26943598b8621da137c55b160109b60ed868f0bb905f610a81650d1e076a03bc26d02fa221c36e88111f3e01dc5ad88851ca5098600b876a80ef05f44088f9f0dba221c066829d0e620f4c130825f102205f4066829d00ee3bb42e1826d0bc6020c36e90eb1f3e1b5c1f68731110e09bc1ac8d41080e3522408c26102fa09b4443881104de349c1e083bb10fd20466b583c1077634d44088d40910f09847ee48818faa08dc87581be90ff34644088d1a8f9b12f47bc46dd84c21b7413788811a4d1b765eb8d55078e35aa130c26d02fa097c13087cd110e09b4295c3f511290986136817d04be223413080491c1639a4079887e84c32234024826d07ea05f412f82611c161b7468c852b1a3d225e36a86cd0cc11b765cf80330ed6012400c825f019a03cc51b8edf0dba043c87d820504621ffc70a4895a2a6224c5e483c71a65224e1e083c317a9223613683f502fa1c761f7841909a73ae457343ed8b020f8c1f684d30b023b1c1f680c30689178e38e85e28f9b03343e64261803201dc06f857104c121fe2dd8b9f00661dac3a486dd02d6043c7f5834486b33a941ac8a5c90ef1b6c368807701be15c47d387fd0cc10fb604185811d8e0fb41f1426d90ee05f406680fd13a621fc1368c2f07820eec6148c2b00962234556426d90fe09b468f887702fa033407e89d3078234641f384190776346c448c04b1d722ab243bc87704da30dc61783c107760f1c6148c2b15322eb23ffc5450ffe09942d548779a4e347c43b88808f3b1b5c00c803301e601943ef879d068920461f48810911f05240ed488d87ce20423e6c0190f9922261618534910f006444287cd915a0a742d280df0e9e18343e6488581aa382a436c6ef0fe5099634e867a84c33e9c2ab87fd0f9905f60be826504de35ac1308bd7078e3552132cd27110209860be89d304be0994130826f19aa35ac41091ad0712020c12a8521110a007c6aa86b707763502132c17d13a6097c6938d2904ca331c41091ad0712020c12a852110da2216019825f0e32079c0b3884a90db007c68f86b710d921e612f83890a521484041825511e208dc18d82170016005c039908d158d1c76130826f19a91a1e1188f1082fb1c740be452b8782349a1e9c86d1a4d05f643c887f01fa097c2958821110e09b4616857704ae3f6c043800d01f230bc0f28885078230a455e85471c760fc481d859f08d6121461a8ed5187630c460c817d0d0e0f4a442c26d185e1744295825f1fb6021c07c81e5104230b400683c118522af42a38e3b07e2) (ReplayFast.packedGroup 6 0x2c40b085e101fa05842cf8161004a35dc03b825f05630dc40f4919b014602b40e28f5f1e6e03ec1a48647019607d401342a3856223fc1518a1285630ac415288ec8b1f1d942c74659a2520ac415288f48997443415882a511510d061a0865882c3058401284ca8d770c841f64659a21a04748414607864208f22e1c12d1471163e47c82a314190d0615882a51c31058607e8161004a0d0426688f08b1b1bcc3d644d390720dc20b0c0250682133405181e9112a03ec1fa80cb09a6009412f9099030a05822b6c9f90d9e1bbc8d7830306e20af43e444cd863608f21a0c25f00ee0d0401288f1112a08dc11e8379007626a4090887920ae0fd41f4881510910d0603b889507ea07a4012825f014602c43f581c501f62b7c065834106c6095487584cd203a10ac0b087d5075a35840df84bd025e1afa266c4cd046e248a1a0c1c503d202c403b802504be0dc41a0901d0856134e3ea89bb054a27521a0c89503d203ec0e287eb01620fd401d802504be133411b832313f21e541a086cf03e60e243e485210a3222fc71d843d09751336012825f20ae01a40b044cba29e0ac415288ee88e70da4239447d94fa25cc51c447394ca0a9450d442da0f624d2215c051041d0d0619189f90d9a0d2400188810d7d0bee26187e484db43341d7425b8a4209b20e6c42f0bb905fe83182c882eb1a6c0ba40698396465c29085dc804b00940bf806904be01c476f8e4503d2132c06f85c31d260f420bfc0690f5e10ac012825f00d20bec37780770f5e1a6412d81530b8611f41bc817f00b207348ec842c82ff009403482fb0dde01dc34c825b02a605fc23942fb85f601a43e383410f5e3ae4239c4d307ea10b635d826311461b041df8bbe85f701a43d782fb08570d0414c82970b860ba40b0434180d2196217dc2fb00d2097c455829900d21ebc26983f50c0d0bee034825f1dbe39144558658855b228c1158bad04c62efa12dc6ef00d201dc12f86990d561eb406f82990536088c0e582fb070d081e05d822282b31b5419a830282a70a6414d804d111d01ce6df88ab1c2101a601280730742081c03b825f02b210b406f826100d2033414e90fb0682389c2618e6d06620f2a034c25f01be066403b81ff00d20034019803509ee0ab41b08ea704b6054c51a83d58c0a3892156c2ad04be04742c742ad92020ab415788b282b301cc012807704be05641b080711fea033412d901b0a423b6a130c01504c1056612f8077004a01cc1d0820702b201c40f483d5085601642288ffb1acd09c62398271043d0f56039802504be01dc0388be10ada07a40668ff50742037c491829d0ed60dc476d80370662145c2918aec82b301cc012807704be020c1ea803321f642d402c84508153443c68b4073840e01dc12f8159085a037c0cc825f00ee056421680731d0e081c01280a8885b1bcc56087ad1d2610b419881e70d2a0dc20acc0731d0e081c01281591d0e009410386f31d0a13347198f9f121505f600083ac82b3097c06f8199015307fc797858d0ace1584480805f11a901ce03b801b02b210b401280a904be081c06f819900e61f54443407382b2097c03b801b085a037c7e68083015200941428189051e083444a803b00e6209c0be442d8de63a4c18e88bb0a250d061bc87ba815305640418025050a062403b825f019a07a455180df053a3f343dd820d13f21b3c37780a906e20cc4736830309861e1c347803b00f502a6054817c82b3081c484829303320754456825f00ee009474b87d5010610b402c8895007601cc0ac834106c23a9c29482c70232218c6568bd922ce174407488d492471bbc1918386921322b412f8e971f3e020c14e901b00e6002c01d9154915b01dc012825f051e38cc74b88ad00762b9a456c073104e0d840c88a8903b6148485244cd9e5e163488b82711e5e27bc2c6447d8b8611f21acc03d1c79081e03b84cd0d561a64352825f113215dc01282850312167c2d283631562005400e80d1115a1b6c06f83590e9e0e4c8bb8379058a076c10385fe915b0a140c48223053a02ec2ad8214899b13344568025110e0abc12f9172920322941588934915b097c06688ad05223cdc12f80cd115a01dc44c81e903b6009474b8dbf21c20e8476d85471546051c475c4c30bb122be2dd828503121bc43f38222911f10bc10a488791a60ac44ea443f9d1210fa36cd12119911b06615826319951aee45191171759098600582608d4f110431d85348c5f31944918d628b9314a412d44a3894612622a5c4c51c4d0096266802489e3130c71344cba29a3b7a23ec2850312037c2df83df8ffa20321dcc7091d35094e26590c482eb1a9c11141658e120eba080c101192a2eec1dc8c96820304041e283b7177104065db83bf192102ee31e86390a690096142818900ee097c1ef8253004a08d411e8205040622bc7058c390ac6242c05d86f315f2399c0358e2b006e088c31787c30d761604771890102e2152a05dd00522f644c2012c25307be097c19080df1ea600941188f9f1c16242a029c7d3080500961ef80251c4e08dc102832104be037c7a9807706f245ec12983df050a06245cf805306c2196445786d912122a24573852900761b04320405387be094c190802500ee097c82c810101be2e7c11b88af053602ec01d805306c613ec76383f880a70f7c129832100ee)) (q (ReplayFast.packedGroup 6 0x81400d81e90dea3cdc77d834107ce20ca249c4c507b110b6004895087b3006c6744205997a17841ec8d771dda08141fa801b118d08166bb8205019a020c2bb825f0036019c07983f5113641443a643d981fa097c2f084e90aee08c4776919715150d062f281650db60d021eac79706050d0609b83379b6a36841dd8da680a703cc02942af83c6230a156c5751c950a9604590e48543017c45c427180be235a12ac331058e14a4544422583ce39ba0dfc43d0969052622890fa81bf1ba432640778dca29fa029c0f1044a1892012d0bb1bf9006e0a4801b00e201dc029814901e6006c01285e121f611440c88be10c8e46c41ec8606804b006c12f814900a60fd401280dd074206fc741825501be201c15782a1144509560a480530036097c03b80f321f606fc228819107ea2f846ec86f3154646c42da82ad156d06fe12f807700a60524019801b21f603c407984e91e6e114406f819105e2167c1b883330036052402983f507422adc32d8bf680a7052400d805300e103de44680f680a7014c00d8149004a01dc12f8be11fea2f7461c825904aa148419b8f1104e20a9421681e906c212240df42a58bc2014e00d81490742009403b8ff51116014a00dc25f054a052400d807704b700cc12d401b854a006c0a4802504be0d0461c81991cce06ca1a0c2a50292009412f88730292211c45180530782012c5b886d8854b097c80e80df1e6e006a09bc4c50eb644bc1fd405391461b041dd88468037006c0a4802500a6138c379813708b63af411a8257809221aa09bc01b04be00940298af90de60524271813700ee08d4024825700d6194401a8341054a13da156c653054b1aac2a285730b550a8e5a086b684af3bcc3308635042d027e04f87e8826f0a8c029d01d00370094029862d0996006c09b82a5003604dc12b84f0854b0c5c802425784be009402981491cce18b400d813701be01dc1bd8c3904ae096412a84410a320d8c30e83d50cb1014e00d813709e2097c02990b1004a052409b801b03d230e443b8235200a01dc156833106c239b44a980690549014e09b801b00a6389a152cf2f054a0524012880109ee15844a7811d12fd014e09b814904be01dc00d854b004a30e412b81f300ce037c26181e906f6088c25580f706620d84249848500a5124e0f482cd1516210c2e987c8855b009412f8c39046a41540a380f684af15fc12b401b826e0524151801b04be01dc07880f3004a0ab48758ea710021afc239c961023a2672156c36320810a8e0a4803300ee097c12dc9a91cce1ffa00dc14900ca00cc09b802500ee097c00d90b1046a096c87582a3055a254a1d9c0a30d15096e07880f3006621dc1c4808304b5006e12f807701620dc40a480f101e601dc1b0813704be009406f837b0636006c875803305f6028c1318855113a1fec40f812d113d098e3ef868b03b5006e07880f3006607cc00d88770712020c11181db0a4214a43458640826f009403b825f04c618b41d984730d563a9c1b18f3b09960c5c3cc831b026d11ce12f802504c601dc0a48e67111611cc1d9862d0e8a1e62239c02504c619641d9825f0c5a037c03b837b09a62afa1d9c25f04c601dc0a4803313521db41bc884a84c7097c06f8149004a01dc0328263216211cc35286990766151c2cb8223017621ac11a43b384c601dc23986a50d320524032825f01be088c0a48025046a10bc10b82fd1cda0ecc475447388e6097c3a2858f04be00946df814900ca098c11a8217216211cc033807704be0b3454584a30ad9098e239814900ce097c06f802500ee124c35286ab06360d8c79d86e10ad2151c71d8263090a22822b4c07704be00941b18f3b0e3a1b62131c9790ad2098c661471d91460f04423449388e6097c06f80771b7e05841bd84d30b1e128c239814904be037c03b837b09a6163c0b083710fbe124a2c7c25f01be151c1f390e1003e228c4bc8847081617443028a7e892707a412f8dbf004a01dc16680f915be124a251c14916821adc2ec81d70989124e06482e911161c720d2c1a51d061de469f44738292019c032825f01be009407980f107ea128c85889f90dde36fc1fb83ef0146007c01386b7044a04442398dc7092608d4261908b042d11ce0128499098a11ca251c3f5029203c4079825f01be01dc1bd831b0b1e1abc35586991d4e0d8c11188010dc2128c317458f80ca0fd407880f300ce36fc0b084d307de02c4051801f06e2200401386b70fbe076c087895c8947130c25184c4854744ac68a4137804a01dc1a584cb0c5a0d042c782a3057204dc647415982b2144a3a2c545146a16aa0dfc4f7023a25b40df46478292009412f80f110024104303c02521d61afc0df82a1129a04744be452b8b4a165c05d44d38cf63f2a156c1e901e21d1405180b109a6076a0b0c52d0a3e16aa0a4c1610bc2181c3238025029215143dd81610dea004403b80890bca183c2fb85b91582133c3ea889507ea38ec00688351116211a0a4c0250c8e097c30387bb0b1a058437a801100ee166c2c987e70cc2197c1bc81490a560ab43d685b9106a211a0a4c8991fb61ddc8cb8257002a00740ed8223029212943ec47bb84be037c3d6cf3702c11e664bc88a30c8a03d23cac11d0f311dae7368f788c0f058412f860684af0ce412b46078dea179430380de8ecb0f6c725464781fa) (ReplayFast.packedGroup 6 0x221c03880b3110e43ec023804b00e203cc402877306922912402c88707ea01c40378033216a0cdc00d88048693221c87d804700960d24191458381ee160a480c88721f6012c0d244d9910e43ec025874c833711c426c4191833606440ed48f58f2621fc76948f38a2e3be2478cc7b05c236b2440c88118a5239600d896b11ca26ca476c01b20f6251239ec05b0f4625720fcc73d03f123ae744862e835f0dac0d741ed86d607b246bc5450ae61a442d548d58226043c0ed48bb8616255245cc313061a271a427c37906be213a45bccbd066212aa459c9b5062e24aa330c6eb0cc122b636d86d10b1d22ae42e8cda915324b449a48a38d563c62450c5a905020a0c1b3905e913f17dc311489d85a23362129c2530501226e8ea867a91331b44716488d888e241a445ccd712c1222608e8156910f2f740388be1100e00dc44383a10349217642e8c528653105c1948414910f33940388bdd17c2201c01b8cdf078233b2440c2e119e121ee0f28a9a90f30b5c67d4877a0fe41442e0801e90e7144c44748558c2610a2425c87f1d490cde269887b066d134e2698da6881b042c20648498de62e920ddc417082a3f8c0e581d503751eee37986350f75211e35982ca90731acc86148318626256a416c6a90e8920ae31a857289f313e462943ed8dd60fb2414c6eb0d69209e55d8fe280631ebc7638ac8805f00bc018482582ce052240fc6d50d9a197a40ac43b0a69201e3e48a8a8bff1b6c36b85ff0fb9201688188cf1365094e1fe825308051ffe2a3839e8e4f1c9c4ce47e18a3616aa3edc7e10fb51fee2118a408fef0aac4dc47e98fd20aa415988f48fd324741538a2a8fc31f8415482b311e51f8651482a712351f6e48989da8f9f1f7420d47c78e9e0a7231ec02f1841165631c863d0b2a409a3ddc31d1b011ee602d8f368f5b006c675479b8036338208fc1df023d070e2d281c28ec31b943b040138eda004a209c01908251e6600d8cec84ab09d412a4069851e01a23c5d0330fed1b1e28c86c685c7107c171477580361dd2365c01b0f1517ee3b687b8856b1db436541f980360ad20b7c5fb03f101de374807681a303440b747958dde1f6a3bcc12110611dde13b8898870705041c14121824200423b6d1a700211d861888fc88d3f1b9434f475b83ea1f82397c46d2091016e00d805a8e3b39b410680c2849f006c629416b82d6093a36ccd991892039c6ee42459b6e365c6bd8245187d19c63388d0a87c70ff41f184ef08051b060ef879480df3c6c0374303860646bc34746bf85020974359c28106620a0a0f5c4c303d613121b9c3670f8a0dca216c96312ae10b44b246a786ce0972127c019049e0d1a04cc0991e9a39da32ccd8b0782361a326c98100122612323c2c516c60b1a320cae91a45181e5138a0b144a002450844ff90820054075424f849e22241a244e98c3e20147e542c3803209341a282c30c49135e82b823688731a2c25b414d8872135a0a4c08b04b9048603780b3029901be03784e881eb1a9c111406f80de1bd40f480f50462133478081c502423cda07ac1e90dea01bc7808efd1ebe10ba037c06f046e03d2037c1e900de0c6c07ac14901ea26c227acc73058901be07a85e100de0fd427a84ff1e6d13d641285e080df01bc3cb80f5059a466c79b805b14ee33a426184bb21921d32037d01d06461bc407a85e100de179427a83f509ff016c419406f9ebe03d46018efb08a20c8c37885e500de059402d80370e99087666d8bc5043a32ca0fcc335058d057e028821282933f640a480f509fe3cda0a4c21903f23cdc36d8f5b03d2057c87d814922020644199837082bf07a410c8bdd17c203e43e480371e6e29dc07a815e8b6f08ac5e844ff80b6178410dc0fd07ea231a0fcc1f90432181a0fcc5e10b3e1bc42f285b90b6e086427f821b0faa1adc73a865b01ea016c7768641097a279c4f889df13f607e41d18d708c83179407a805b1dda279c50189df13e607e43048d7289ff1bc478084ce89eb3bec3e78ab91e2513065e884c11abd13c61dd8c048693130c31f8772856310bc108426789c227f207ac0f51eb509461a282510e5d09061df8bcc80fb01f426b4205986a099c66840f58bc2081412f80f50de207a474982b103e607d42cf8f5f04820dc41a48bdd038909060c481f503e6081400d8e2f09fe20a441582b9048235e2158c5e10b3e03d437881e90bc2097c2c98f0109e203ec07e9197056113c62f081e9040a2f8427883f5006e1f2407c44f19e6e13d4278462d859a210a07ac5e104be03d42cf8f371d2e03f48d682b083b3076480742b181620ac2303c6f5064627e2018c03118310d0631d855e837f05040df40f58bc203d41f7876107ea006c1a04493898610ec25d40f5980617842cf919b040a097c7fa8bdd01ea3cdc2dd8aef0e4a06cc73f8a8b03d20dc4022879b092503d61028ff504be20b479b85bb03660c8c07a45ed80321ff435945b598d211646b243c3916e16d41e383c31b8916d65f583c117e1163e330903b0cc915b6241861e8ad30f1c5e5454b87760ef45ea44f78bda355a278c01b106508161028f5a8997006c26584f104ce3302278c01b1841134e6da83c11b2d132e00d8cdc8957006c38a8cdc840b407410244a38036337a102c205003617841fa83ef0ec20d064198f36840b03f47af82cd00ca))) (q (q (ReplayFast.packedGroup 6 0x6de007910881ff10d469b853b1a6500a640c841a8047225401480230e6206dc3be855520a61e1c58186d700b208c42d480b307f6300c26e8501097a03fa0dbc8950052138c02c823101ff19e43f44029804616a401480ff112a196c26184a900b2019c26284870166300c7e584e90a62201a07fc89500b20c8401188950b5200a426184a90942127402c823100ce015c2c28309098a114c2cc80b3180607a418d85db151e125c0648dc10c4a03fc0db8499086e0bfc3668385069606f4445840b0e4e2224362876e837b34bc21a821f1a9a30bc7288432836f2a3c0f484c50612137c3138843056e191c1af89651116102c39388890e161c343a387a7191e1a7c51e4029912a138c014417d8c5604e489e4029805218042cc88950096008c7058059046216a402b85850612131426190471f9623cc2f983af0636125c2f484411f3e1b8c0db817d19c906de0db90bb0602109453f899d0b8629f20dbcd6506020f0436c402980462254025806b001e00d426184a100b216a4262849909fa06dc26284fd09de0c6c0de8029060210944b08a7d147204b453f41bd898a13f4656896506f61e8a0dbc8950096008c0358035098a126402c8231052e3e7c13b8b5b12c905f60be8ef7056606dc0f6835b037907b64ce808d130106de4d0811d21ce158453f417da17635944b1856112c1008e011889502fa243c398417d8046155444a87310b8a1a1c271867909a5008e1b488950b52169c2cc80b3180601640338837004607a42ed8a8f02fa032435b8dc10c4a156449440238166300c02c8067106e008c0f485db151e05f406486b71b8218942ac84b7088e07b452a4023825e40f45fa81e5004605f40db86cf12111d9601388190ec90da644a80590642225402585a906d215147e588f30be217d403583af076200d425b868d03aa2aaa24bc0b9122d0da644a8059009616a4705806b001e00d418d8369092e2ada1b4c36912b618bc162879f131a0474632436991d60da23f4ccdf19da0f0467247878aaa414233cc3a10e623e7c002417d95be05f21d6c29720ad0bae3f489c113ba0aac46c42978f5e0a5a06ac78701aa03641d6417382e60d1c33c82c8852f0a5c75c851705d525a63ea8a6e80030654000491786d6245c13e496588fe1f4c3d84917974a079c27e86d11c420a740a441bba0be06ea27ac7d505e6245a14ad0650dc20a5427a495d863617762ee8236922f45b427c43018566245a014c029133e01dc1598925130226844ce897b132a078c1ba862b060216c4883495585220922159c2b3116124464888a8092a708ac5e9494f8636135a3fbc7f713890ace48c88c3025a23da071cda9189a038c60442a785660a9c511494d84562f22285c50b04b905260d68ec9029125061799064927b0b5466c489b9136188249dcf791cc2415a15ac417082a035c4c342978f5e3ae415a8c7f052d24e61eb8eb091e323c46c64937846e0c7c2ee4497865e3a2424b4935a2c23392498cc79041e283c026841c9033034c40c492f809a106a0a8c6d102a10d061d283409213242425b487990f2347a495c31d09890246048868a8d6b19bc35a43078d1e0c1a493c6cf121113864d084e11329248e16391d50dc121e643c8d5685af348c6b182d719f9244e4ce88c30846262a484c6d50db603d23d8cd1f1aae0b846304515842210bc33a8211041e10ac2178015002e1452187d181061d08b61168d64810f021c3d8430b801e3c52119c40312120ff207bd19701ed087678d821c82cb12fc0b284ba843b231c119823b0f760c2c11d801b043a26c22cac695072915fe1d284be867f0cfc2bf430b80360c2a119c913047608cc03780111cde07242af8595060908ce1198922861f24ec18789469247244c13884c31902157a489c5e10476087448985a31361244e00d8a3e8003049c0c58001004d1f860f088b08abf157c3f0491189ca29e2485c6110c3214d2113c227179924261eb8500920f1594502457f8afe19fa1d5ceb90755240646a82c891db387466e48e581760c121d5cc8107562dac2ac83049177072476848b98b2e14d2443ceff089d20162c389688f97161c37387ca8bd313bc2f447e18fc224dc187892e8fc30c5c45c473d89ca244218ac8871ef109c64028271062a343a138c8050e7a07643f0893300de006c1388be48fc3006c3f08937126a22ce2b08db4910f398471984b3096a156c8524805949a0764499830d1009175600d85870ba9207602f88d2900b116c4e14271862e09c218ac8b306260c544a347e1862e275a3d5c2d319b10c2e3d58313061624ea3d5c92b061a26aa3bcc0cd232d1cf600d8d888e57235416545cf8de61eaa2afc313062a22ea27bc10b092913663ee841489a3100c1fe84d10af90d2629487e0866f222c08e8726841b16ec03780110b261de405d820d0abd0cce53f89190846296a10fc4f719f5081e17a833303b50676559881c83271a743488206832306740c981da80b3221c87d804700e200cc3958337110e01c4079834909b243ec1fa8451008e03c43798385032202cc00d888700e201bc01990b500b223b44728fcf043e173c4ff4337910e01c487d834901e61364379838508a200cc85a87bb0cd20cdc81d84f889b3221c03880b30692221c03890fb009600cc85a8be10de61eec6ec84d90bb2196c39e43499202) (ReplayFast.packedGroup 6 0x121e2439042814b00e4052878289131a2c48940a5890a12040ca818b0022029401c8001033e3d3c2448ae68cbb197471648cd8072029400047b786fe1edc1c046858d0a299222acd9708aa36ba0e9c1d103a51fde3fb88cc92fb418412e45c3890a04ba151c97d090a0e7c28b9095054612fa133c26714050a8e01a82a30b8525f60db90be879316a41e449799c1601244b54973819a24224b7c41505c2105a4b6d011139909c611c8270926301a411e48eb823a25ba3d1c6cf05ee1e8a46ec5d90d6e23122d0cf791fc61682259c927096514de2a484830a6d23262419042914f00f42428f6691271aac3a248818a8a36ac7d3848b0e891e9e31a86608c732374453453f84620162211c09b008a002c0e9819508a10f4e02584bd10ee01aa14dc0f5126107fe4408cdc83d7196c29f415f83d614fa039c01b02be182c1e987af00b201cc31c916080e7057c305805b07a60a6c0398059003623244d987af135a108c4db81cb1d2607fc3a286050dda303a1e9c059069236fc3d3854712da23ac449916082bf016c02c80fd07de0fd40af8d77019a0f4c3c0415f80b207146df815f0faa25b20afc05b1dbe07a40af496d803626c222ecc571a0e117468648418e9e21024b5c23500b125961d5908a92c7086402c81d892bb1cb41784955847a09c24a9c323014a1a3a42ac1f110a90cd619a8370929b0164138492f825e31f2484c05901f511be237903c91b302cc44dc05901f921b602c88c48e5b00d401c80fc8d930d2416445c9858a0b1c00e85c88d4b11d481e469b8d2e0fea0e6c0b3039919ce1b6886c8b8f171c44d465580e209c22eec22305ee1b822d0d057125e085a2bec5a10045156e0108fc1191d117e1d284b8866f02344f442c18952130a034d01d01fa01a401c80b103d20bc409581d103aa03340f48237129e25742ad894c850f0dac14141cd819e3e7c0e641fd92ee250c500812d13cd07e60fe828703f21cb2034c06901f9059603783368233195432e816480d3046475280688233407408c41cd81063db208cc069039a04642ee41cd846e1a9434c842f0581046618d87eb038a08dc03481e906f63a5c4ae8adf0d92253c0e6855b0d3619cc2be877307f101a608c845f016607a418d83851d2e3a3c11b81c50d9a4194034834682ff145c28d817e88bf046411b82f303d23a5c22f41198232177674b894f107d046608c819d00de09ec6df82c183d20c6c74b85dc82330c6c05981e91d2e03ec2ee81c50fd6253c29380ad0f92046457383f308d60b0400d84f8858301bc65684f912120b044f944f18a8e008a232c6a50d3223621dec3bd078e0eec60043bd9bea0ef460943bf877e0f1c27843bf9bee0ef460b4301981e381c1df8dee85ff0bfc18042c1803627fc6518465058125362f1883e81170bd404581da84ab09541d6445f86f6117a19fc50f067e088a3ebc0230fad17760e285dc927f2a2c064880292631c241d848eb91d6337a494c5a91142100248bcb8d004511162228e6c804f07c402a8026845b08b4688433d93fe1584500408b81160cf42e4872a9227249c25d49118bee044a486c58b21c1241e4f690b3120d220e4418d2691af1b5436688d68b6f254c6b2453f99d216dc6af453b8a7635ac29f8d6c8a7714ec29c8d6e921335945e983bf1a79107e51c841f14610c9e1938e870855216635988590d7d1f860ef87e091d7253469948e78692421a470c01d087a10e221fcbaf087d1e4637887909183230447348d98b2e03d2460c01b13c6281244cca87140122362cb890a87730ee414e47918f221792443c095134d21ee63082d119f5089e1138d0a90e3168c01147fb8ffa1f9c082416b803a05ac12e40e78ff62922072c927096d038e07180e701c9170e098903d0b85036e14780da8baf1ba437389a6845b08b45e943338666175a2d7c6e70b5d1f1e7ef82dc886f2b2421b476d8eda1f1a1a0c5c10681219e057887a90b70d8c486484382822232034c1d100d11b1e3b686c685c315ec170481183ea219a3d3c1f311810b0e16183468f3b019c40847298de61ca2128c251068d1aee37986ba800f115c003477d80de216a39fc0f10f39074e0e381d28b5f108c2d7471d8e3a32022f6c6eb0bd91386270898c8e63280c4fe84e512ed175e2eb89048db33bfc3398f9715611b4e488899e8d3f0b740018e168d0f0e041bf86d1205118e647089fe8c4f0aac4ff42058036279447482ab140d073e1028d248123073c0ea80908bb7127c17243339226139c19941519b7e0d240094029913200a2094c1510f2a1bbc36940e98252049c01340e781d2039c5d845c3820e12ea2c5c5770e7e3cea089c2c9058e044c76542e18526465a0a1c5230c72050a16ec2e105ba21c462c42dd85ba0b6c63642e19a0a345c1708c568aab342c6ab82dd1a3d082610483048a63235416245059a4624fc63244e98a0a05b473144e39c96105c2e083b089bb221c3e2449f8bfa045c22342ff85fe119422b8c9a80db012403644979c662b24498445f82de19a40e642b5883231e415a444790321f747254437882a105c02680ea886b459c65683c717b110ce314813b0b16127a1b4cc61005a30ba180c2ff1bf2117c64f40e597ce039462042ff994a37ec22c8e048407080c4aa42b39d72106449d41ed803a201a0dec197031a1142011c0230349)) (q (ReplayFast.packedGroup 6 0xb7203ec277031e09dc6bb800d00ee13c401183e701fa226c793839f0b8601f41e98a47026501f66bb80f509e2008c44d8f2707ce07cc07e8065219201f400682770b8601dc08d86d50d9a1b5c19f819c8237008c6bb857701fa226c00682770b863c9c60183e700ee07cc08d82c30ff21a9c099c08f0f61046e0f981ed04b903d62d4807701ea1e5479d40f58b5203d207bc9270fce130a07ad1dd09f615dc12c86af001a01dc09980f50d2e016c0ff40f58d4615dc0f986db0c7603d2006c77b1aee03dc00680fc81ef15dc4128d77037209dc1b08f3a801b00342bb84bf023603da006c577001a00d47ed886704b9046e0f280150196051428540f7897e35dc0f285770236129407b84130d4a052207bc57704ee03da08dcb1f097e42546bb81e50aee2d0416680f90976465c75c83a280ef046c2a281370f2615dc87083d100b201940f983a312d60f9c81d8e3506120b3403b88770e2e12da03bca47096601dc6a7411b82360f4402c8231031d04de1e8811b0a8a15dc0f986a90d3a04dc29a890b0bee0e7c0c981f70c920a446bb89291219064e1e8854503e615dc09b890b073e14d42fb87fd00b2019408d83a30b1609940668aad00b613143a941378b521514291869d0d2210bc1e48d7707a2046c2bb81f307661c244868259104200744b58aa11fa214ac0c982f50fea04dc3ee84331a9d0f461da811b0a8a3a9487043c9819a1db21dac27901f90ece354861503e6151437585770d221fec3fe8d770fce243412c88210e121b64227801d1542422c43e831f11350e8e011896a84a71f7400f40f58b4a19bc07a415782ae023c037818103af45244ff418189460f043cc416580de01640b2901d081601940ab808f0866060400d805b107a075c6df876f11021adc39d41d79d4a06fe2d28464830301bc3a6883309a60ebc253884b1b7d05966ec843300b2019c85883a313f204643678181003a178c3f741578866055c1cf85170d6e05940df81d70ab2094a0ebc4330c660594379858e837f055c1cf851f006e0e8c219416582ae0e7c28f803708660e8c2198157206e0e7c28b86b702ca425425a843f08f218ba0b2c157073e145c35b9037006e10cc12984b9097611bc02c831f1d1230320abc1bf006e10cc02c815721620e8c0b281819d7225aa0b2c3b504a5055e02c901d00b2023c0b2831b02ad059641e8dc10f360eec3cc415780de102c02c830900ca06fc01b84331116015c0eb872703be0e8c12983af0a4607a408c843d11c2059481d848502ae1c2c38687470e36060431682b7191e107a0c0c09301e224040ed8ab303010e8e1d982cc837f0164219863b0d6e0e6c04781bf124e20f400d8d9a837f01bc36781e9070a1b6c219863f0c7615641e8878106121adc319840b006e023c44580570a5a075c39381650232050421e81bf207612144448c6d0e1618143a383a30c5a0adc3238c8f06c628f21d1c6db0daa03c41f483f50b0504664268806811f0464047862900b2019405982cd086625ac75c83a3073e145c770821687470ed41cd82530d9e1b5431b886b019a17ea129c7730971046602c832100b208c4047806701660b342198119098a0e7c58f85170a321adc25c86db0f0224fa08cc43300b2019c314808f02320194037839b03ae102c05982cd153e201c5b1843d0c3a0e8c0b2848518da18143b7411980de02cc166888b03e6147c00c88511b820f2471d876f076a102c1b5812d0e4d023e02c806f0166023c3eb90b0811f016403280b3059a10cc12983a30d7e21c41408603011e160426883e30232131235fc43301660b3402c82530ab212ec75c82348ab31b3c4fc43a3896e12d42ac83ae84a7016480e80b300b2094c033843301660e8c21e8806874713141d18e6b1b85094e43882528c530164314831b075518a605982cd086618fc02c8c1b03ea019c8458117100d10ce03b83a300b101de03b806f11161c9c0ef806f1116015c02c901d216e102c78686290f121e3438983bb0f7a037c52b43a380de222c18b901d081501de02c901d00de222c205831709863a9c3b78605216e01bc03b843307760e8c706886f03ae187a34dc3e110210ea61fa80228477069c11d8da71b6a0f1c5f241a78b8210541d4801f16e21e444c385170a42170400f84150ab2392c06981a70d36008c35f469b8e321a6c2d5479192d2170420a83a507521e420d3c5c1082a0ea400f8987153225a472583a50ab215743c881cb03a2148428b8e0b034e21fc2d580230a5d261e2e084150752007c70591da92d308ec2e08415074a130c67441a79f7a069a353c5c1082a007c35386bf92d201c2353c5c1082a007c542823b1c96034c1d484190a46148428b89870d4e262c35f861d09f1262e2d18b7100451a9e29085a905061a9c14049878b82105400f83a91c1525a62ae82348477170472581cb082a0e941d4855d003e106411d8987202208dc035803709860e866af8d4f078234c211dc5c1082a007c20c823b1e3615741d0896884773c6c2e08e4b01a610541d4801f083208ec2ae8521046e382c0358803006e008a11dc5c1003e10542ae852f0475261e3dc860a92ff3e7c2ae8fe28f7f0a1449d478384320162345c5e50b7220ca021c1b7008506a60e881cb035111062a280550aba0ec425383af03e2195c2b985350be617dc22085c50f7d) (ReplayFast.packedGroup 6 0xf2c0eb916087970dcc10c80590de60f2c113c9f916b6089a1e5c21900460fd444d838b96b645821b9c5a300b6367a1b3d07704690c9611a907704790bf614581f70f7500fe097803e800b158c00242fb98ce0b7c6b4427991d609e217bc04508390b8e00e872285971dfc1c542458dbe1bf4826421391861cf448c41ed8a1e211a09ac0351f7a06f409541178a1e18ba062c01b178101ce0418718803b1a5435586a10d5a0f2c03980c50c26152c289801d0fca3a9c097811712ea319208bc1170d2a1aac03986a10c26152c289801d0501045e34a86ab0d421ab41e58073018a184c2a58513003a15543f28ea70166045a00ec5f70662424c00e81ec822f016c4ba892e80e7152c03984eb05fa0bdc1e5852c80e7045c1e586a10d561a542fb81f5042614ac09a86210fba0b8c2f38072826b1aac295851f079617dc73886ad0c32113409a82450bee0b2c00e851d080109161b3833100b60c942268db308aa0912171c3cb06ce43641b94213822e0f2c350806f0bee1aac34a83e309fe12fc30c836303ea1f74165801d002e2f840f6821309820db417d805b05c512fe27f86a100de17dc2e380cf097d13fe2fb80cd097f07a41b1872a87c71a846454117879639842fb811721950f2e34a86a10a9613fc35086ad0aaa01bc2a586ab0d2a17dc0fa85590fba1d3c2b480c50cb612fc1d583cb19020f8c2178e951dfd15a626184c50fea1c2435b88bf06f20eaa27fc51309fd155635585548ab3186430984c48aab14ac28f86ad0805152e1b190448a5717dc1b182cb001e10cc295423984720884209452b8bee0d8c163852b09d61a8434a85dd05fa14b61b684e88a5717dc1b182cb003a1ab456285490a3e07d43ee857907fd147e1b1851e842710bc109451f9d4e17dc165836d061514762fb81f5080615e42a487dc8a1701bc008872483130a140c4874e84af08d412b823c8a0f411427044ff898618fc275435186a23e22278c3510df113ae3508695044513a64b5827089c3337449e8c528773378c1dc44d191c610944ff44bb886e08da25cc4f905e622aa25ac59f16b503e607e80f9019e055a252c0b11682055c07e41438b76050c507821c893f1dac1d64477932604ba237c78f09d506ae0b38361035511963da85e488bf20bc4ad40af815e02d2028c051111d113e12f8cbd077e2112224c3310bb9111661d817b1ad110fe8998234810f021c715443d99f20eec656439189c2402c1c88a6285c726bc4d989ad05c626d221cc9470ac22512219c4831e71107e0f18f328827234c21289d48227044c77440df8c56102c72d80de8817077c7bd43e3897a11121e9c31b0a050f4615c8052879b086402c87d487931c9481743bf9fc620844b743839ef20e0c01342cf859e0b6c62a43b580e2231a1d9c023110103de07b83d7213d0e8e6358c530b9a31a2180c9911a1d0bd600d80f105872f04672827d878e33b213cc95b024a2482132c2a30b8503260648059216218920ccc7b50331097640c841684a3249c21c424988ee193a120c65b0ad9043e03782c50cd2248c0878ade841b0ad45ad420180b22ed20f9d0c90a2e414a0f6c1f31081079600788e0838b1b6c3d141b986c616ca0d6c63b08bd067614884fe81b7013406d41938b3a13c2006c06f001905ae27784e882cb24dc11e414986d6213a09bc1f50bb504ce4a7823c800300e4000411b8b36083204fc1e5013d04660f9872882230c4c28e410783ea127a07bc3d7003d03d605980b481cb13f40d640c58c2a375a05dc309238201a205ac06f0506003413e40ad810e0962047c3e70e9901f61df830080ef141c03b854b0ad101de1208d3880e7016c3a9400d801a01dc03e80730aee023c15285770ef207cc0f481db00b2019c08c8107021e18ba047c07300fa063c0f485770ef22a2c484853f1aee1d24041873f0f0101f603985770ef23a3a039c3b500b2019403385a704f209dc00680770aee07cc60182cd00e602ec60d875b0f8a398403e8023074645e42aa8f7920be291c047407d87e20e7c05a8003092901ce13c82cd00b2169c13b800d00ee15dc03983a3073e019c0f981191d46243c77086cf0d9a1b4447080c502d501ce29f80591e4e01242aa808f019e01cc07590570b1101ce0f9897f0bf60a4412485a108920392029c591191d0036029800d01fa01f406680ad0b52016c36e829c80a701dc056800d00a624c40394053801a09e4743807c801b02b403e800d00ee014c148805b0b8a09dc1d181650b861ec2029c07d00b2033414e853f0402014c13b80f480a701f407b807721c2151c0668ee103e61d24041805281ef02b403e80cd0b52016c14e853f03f503d603b82470f8d02b607a85a500fa03d403b811b03e603343a4808307ea014c3f581c507ee0fbc056841901ee20cc3c040f783e615dc07b87490cea01f403b82911d7221fc47a882904a2130c744891280a7016407987df0c4a014c1fb81db028204441e6411b9dc201f207ac07d001a01dc07a827704f23a1c08d83e70b8610640b288f08237008c47640f580fa43842a380f5019a046c1fb83eb01fa1064448874c823736a46dd83c11b3103d6870854709be03d43a48bbc81eb43842a38dbf00fa07cc06688c70e9a01643ef889121ea2b3c547407d80fa15dc8cb8d77151501f603b800d04ee01f41f880230fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x40440e4868106e20564065805f0126006c4bb811d13ce0c3476e82b118ae343c385809b1f7a12f42e1878517d627ec5f883b71e39032e049801b11c502f600d8a0081570c6c11240218036280408a831b061202ac00d88e30036279c31589430042156c38982b705721ef44f5910515ae280a05dc0ab016b0454057c01b06420c6c046c9ff1402238c4f3808d128502ae02d878103ee0454361806f012601044fc86e30036400c50040a1847a0452049d01d022901a60c7804183d2014c152821b085601040e9832700a60c6c057830900d228ec4cf813903be04741ad80b3016a0d7c525866b01ee1d543878743017618045524069863602bc18482f50f7a1c7c389806901ea1932034c31b153e0c241ad8e011112024c02b81b11d0e01a411b80cb11e6085a020c053153e07a402080a106be0dec066831b05e60f344ec40a18082043c0e9832700a602bc54f80b5150226840558561023a000c6504041821e074c1938053015e2a7c0f48309008200641c280b51502268437186cf015602842b081df023a037c44181b5147a2574095812f14ea0c6c183868f030a178c0f24041864e014c54f81d300820c6c02c89d90aca018c5ea404180a60d7c08781d3064e02bc54f83090082175c4d38983131215841e8404180a62a7c51e832703be043c191805306be074c54f8041149e1ba42b0831880830c9c08e810f064608641a58053015e0ae40ad813906ea077c0f480dd0612102c1a8870b017a1d1c3a8895d05da0bbc1958c770aa201040fc410f83a60c9c0298a9f203a10b44ec40cd821e0334298442da03a0164018856500c62fa20e9c053153e01bc53f832700a602bc037842d03a6014c2a9835f063a407402c80af00de11cc52489d5147200c403182b9176a2f6c3968002885b0d6c4ce40af86d602ba0e9c05303d201bc216835f070a02d423986cd015631640e98003068910b6037842b063611f2215c8d900a50c9e2158053016607a480e8059063a0c9c3ea89328857014c059842b0636226a215c0b3016a0d7c54f842c85eb181432540f586be03d2152c0b301f1086e029901d11b103de0ad8fb480a703dc029901d063a01444d8405381ee0c2410d8059063601bc500894313fe279c19e86e900a60c6475381df12ed014e0378a03140227fc4f3833d0dce22640fe805306c238bc15b8e1a843703dc037821b13620c6c11b81f713fe01bc50086e92005086e0378219022a07364838cec81f7237c4fb40f7803607a467280f90036339407b81e905ea03ec29f81cd02ad03de0f480f7043610ac65e421b81ee006c10d41f580360f1467640f7803633940ab80590642113407b41f383ea0a9207bccbd01621e6400d8ce500de0eec0c0879b0fca0fa40f983f32076007c07b8a6107961eb2226c01b19ca113402c806504be07a4037889301f212940ab80f107ea0fdc1f78801148e138c3b484d2889b006c0f484cb0d960e141f786d119ca007c0ab443f98f2283c20d442b85ea03ea1f1c43f00e10f2e6c985610da50a9607980a30549094e432883700d6007c523825319521e1a1c7c15716b50dce62c8d0505a233d217bc04b05ed0d762fb801d0c450cee10c8059126909262a48248811f1aac34e83850396106c20b805b011d0cd633d81c2841b0f34106893485771abc78c42b192ea04bc62b42a58c4a03c446a42a390ca2dc214acdd1078e372a137c96700be246a134d0eb19c9081e103872a84cf327c6e682df1c0909667b3887884ab0bcc12a4245979e0f1c6ac422784ce27ca0ddcfe303750856151812e8423164c43441f1822a205a0f5c02d02f609120d5c6a10cf506360f381aa822b006c4d8811513c207a44b9801b1362045400d8fc282e71c0c3878110822b1ee400d89fe80a30f3410c805903b2086408a80310de60de40c6836103e201440e8817303d613e2028c2190de604541bc81f1031a0d84719805103d600c410c805909f2207c2e188bc83e305bc334805083d708647198059006208420c6c11506f200c43798295031a13e410c805903d5063610c811506f21bcc01881f1031a016414a8cd90856067c7438269178107c614a81f100b20dc428a821509f22f0404d812f02e6223c13782bb1c52033434c80a5197a1bb210ac65309d61834309874e82e7026c1f0888f1c561eca08ac0310de608641c28e2d039605cc1e6822701360f8410a81150f65089e28381fe8423196c47d41738de60e140e38219079a089c108820f0a42005400b825902e5089e10c83cd0de60e140f481c70062034411382b1042a005c0b9881b05490ac611383cd0de60e140f480310aae0a966cf824396b63392113c219104d00c6379821900b2089c1e683730486016c19a8e3303b20f2c719805b06f20a9401885890c150a9624b8363054a1ebc108842b06760ac2152c581054a0ce402843358486016c37986350b1a0c74560835d0a2613ac3e883348487086402c838f063a090a1c7c22704320f3424b838f07c60db4379842f06be24e21f1c227079a0864719838f0b821bcc1e5c3850396106a1c7c219079a089c413821086e70e3c113c3730bc2089a1c5cbc516de2eca134c06300c209a2113c38b079a089c18e83cb043201640f480b3064d0e2e10c80590715089e10c80590de6089a1e5c21900b2458400d81d686e7086402c801b06e6) (ReplayFast.packedGroup 6 0x38cc7bc871d1cc100960128963015501a628b85210a4e00e405e8085129a168c02c806903b202ae4ea88b313ad01a62d1890f0a4e148c28b802506fe0e040e481cb0d9e06b405587cf0aba0c142af402580b201a413b89630f5e009445440bd82c236fc37a85270a2e148c0444085802625342d1894d032a2d6c29385210a2e00e402c806911e63c12012c3171a1d004e012801310d9009600983e707ea151c1f8889b002225342d1859913261fe45ad803900b20094782806983b2275a012c5f51ed2214c404802480270f6400983e711b9004e00990b1047a000c0d18161017a05a41fa80371ed20214034842119ca1ee43a2406980d207a4171862c82d3004c11e8003017a05843a2877d07f5000e1f88002817b058405e823d034642c40d38eff0ad6071c0b4837106fd069e11a804900d63ef401b849b044e357205ec1a30026058411e806f03f63e9c2d58575003e0e3c6728f050179068e00981610a2e151c2a2859b034627e436888dd151e0fbc00f41a389a6006c2688f051401004e00985450cc5004e80881cb1bb200443798161047a00e429085290aea15c42cb8593105615cc00987c30c6610741c782430036081404983dc82c316642d38161031f3764008803882c308f40c7800302c208d413d89930b4e16a41fd81a307ae243c09a880b072235720d1ceb90349063e11e8161046a0124858827b1326169c2d485a307ce0fc41cf803704a60e3c03589f918061b3426d81a282c30e04366837f038e063c4c985a90b4608f40b083e707e22a6426d832916b6068e6ff83cb1bf905860c7823d0006169c2d4896b00923ef434682dc80070fac0018dd90de600441c381cb042226fc725812196b6353a001c1a30576000c1f583f7024236fc41681a71156006c0fe837d02c206d20fec9f90369048609085df0b36089437a8f5f06e202244a683871e02095c0e482bf07a906d62688d4e834f1a1c46e41a387ee0aec0d180110b4e16640d38e7900720cbc47981b50f6e12cc13b849f0a5d06d682881a480731bcc01c41a787ee0fac00181a3036e168c0da800b1a9e0b741c7835f0652069c05483b10f8a398416241b587ee068c2d1806b03fa353a0d1c1e902c303e46a7400387ee068c27e848d02c221c401a81b503d2000c07c8128836b068c27e81b482c3068c27e8161008206d67ca88c482c3068c24684fb08ea0fac1fb866302c201bc37a87b90bca33943a585b91fa905866df8161066e00344fc80fd18060b3477081e9113606d4367845109d2103488e43378caa23741948419056625ac09941a3866e0d440d1812e864f083419341a3834638b47a386f306cf0bd42694351825e068c760433790e211da19ac6cd07010bd617a8114864f06146724319822a2f02178c5190a5215d426c42eb9fc61492173c10309921b7c23742d7a07608f2164c8b1084a258209ac1b702690a863798ec483672a643b941a1904206cc17b4195831e0164790401980321ad20c5cce505020452094d0fd1a1502a605482a1042501fe4b38805128d00e63f3866480530de41784001833e0b5c00c88cd033e06540d082d71e9e006401c80290082067c7a38b5b00020c840cf8f4719ca02e4010c021028d000600082d7033e006403f8039032a06847a787c910323d145ad4001833e006401c819503420b5c7a7807f0f921fc400082c910f204a43f68f4719ca1f6c17382ea80ff06540c5819f003200e40ed831912a500060ca818b033e00e400081db0fda00644a9400185ae123c02c819f0592006403f800100f50b5e16b8319833e1fb216bc2c900723d9c0cf8ea70c3e0b5a164c0b9059202c405242c9833e197426240ad815a02ec06c8242840f081c16443098c0a0c1e049894685eb010418d808c837b06f43e0415b8dd6056a065c69d066900be01780ca85df13d40ec42ed80b20d9c057c2d300b214fc7de801505da026c0de88711e8e02bc1218f9f1fb6132c2688ce485db3ef40228047002a21c422542d3890a1ffa150c2d305be315214ac3d70569084e6368d0305a202a20fec38f07d621920b6c213084a364a0a6c01116b60f5c2b780b70a2e0e6c1fc83fb0b4e053436b875d09aa1bdc7bb414d87ae38c402781d1029902de1eb816d06a61f7422385e9073a11c41fc83fb016e36fa0f2c1e503fa276a0f2c9d70ac2079210dc11d054107f60f2856113a9079602c81e517a907e604d80350d3507960f28933008220720f2c06300c2010445841dd808227e20e9c2b50799020e04186bc836b03f4601879c83632154330419999b61eac678418588263cfc41a4035806a00f444a417d897a04ba0adc6130ff505664748949140e0cdc50441478036043e0aa89fe81ef006c460408d8036023207ac41319c9037e1908058819b16240ab40cb985200b462d40ab8986343a049c0cd01960c5c30286e50126006c08a88e303c6017c0be81dd13ce27ec31f814701be25dc07a89df0156189a07ac115004227d206fc01b019a238c02f80cb062e18143728093022a0d6c08e888921ce1b1419e85850331033606583170c0a1b94049801b0d0201bc066897703be0474360833d03fa41c487389fd03d2010403489fb052a26f48a1814715be2592066c0cb062e024c00d804100d20d84687889909862d0440740cb817a024e08a8af900b6045419086f30812)) (q (ReplayFast.packedGroup 6 0x437c23c8d4f090a44dc0978359217e067c28b850d0f523d94227801901fa03ec07a80da81f73a9c009828103162be407d4097847a275a03cc4230166382a003cd2f000e3da46ab4019890e355a003cd2f00f211e40098601007a025c00c8d4f090a44dc097813102ee00042868cfb043e354c65c8d4d1aaa14ec6a8854f071a115c34180071a8a045c263811b04d61504666411b81ea431208bc4ed0bdd03d620883bf06ca06ea03ccd2f00f2025e4538d4e80f31804094402d83f6006c1838a08801b03d408b82d30a8e43241cf845307ce046c03c803707e20fd4009800d1ad2355c6368d5b088a00b4264810304261b7c0b586fd012e03741518b74801b01e41f38547073e114c86482d307e204846338c6118c631a42f584c9001a1dc437d8431093a04ec1dd8c5c801b0b4c1f88c670a8e432463184c918c20f3c827840718a231740068a9882430fc4009812105be344209dc877153104862a3839f08a64324009817b05be0b9c686411b87ea004c6128c1905be30ea08bc2d307ce004c6848c5f05be352a07ac0130716151c1ac40e9802608f206bc14d02d9034e2848298815f096c1c040ad8fc610a2048c123051902360ea8913098501b608181ea80bb1f8c2754053920a256c02e808500da04bc4ad8a65131a04740298c5710620c344e68a3322f6286c34285b105fa26344ad811d0e6e1c3c52f813b029d01b602e812f120a256c0428a65131a04740298c5710620c344e68a33190245ec0fb8a1b0d0a017c212846280a7047419080531399017642481e700da079c4b68a650062256c7538a6900ba10942b2884913e620c411785d480db2be4749805111a1014e018804d80ba0802011c3210b9d008606b81a901a603a2009c013009a008419086f508ca1a2a010c013009a1e5c01083210dea119416140218a8e004c037804d006e0c8401284c300d6432460a401983de33ea009c04d0636004c0108321098a1214011804100da13440468019178207d466f401380a6024435580128123008404888c907650246029804100da2d6c02683210042131426180190122008c13b846b07ce1ebc09982e48123014c020804d00da2d6c19080190636004404680910f5e04cc17885ab046e05fc27c409186f201040368b5b004201341908577077e1ddc16080ad03b5014e020804d00da2d6c1908021098a130c18d80110122008c0468053077e0e94057888103fd014e020809100460134190831b011a07fc02984e0815f22340094091808201340368b5b0642008426284c300320c6c23583e70832135c172406d809a0c8401084c500da064c011848306b2024413b87b081230084020806d0752064c011804d064213141ce83e708d6166418d84c3003200440488913075a08da036c04d06420c6c020808d19c9014e488888080430134190802080330094020804d1cce0c8400884c3098a00640c98023073a2a648648599091100660268321098a010405784c304620c6c008808d04860d0400c85451102184445c401980820134190831b011a06dc00986c909f1004e02985a50b3e004c2be86ef009a0c840208021070a0bd426184c50396090c27d84af0031014e2d2859f002615f40208011009a0c6c19086af06c6008405a84c3098a090c0df87dd087612647d885fe802701341908013098a0092009c5a907ce167c026831b0642010401080b5098611ac009824305ca0e9c5b8404d8236014c07a8121004601341d4806d126a045c6724121822a0134672411b80b2013407a88b500a6339408a83a9022f43fc46940f5809a168c044c11519c901c62db8cea809b014c02683e701ea04541da404d822e014c0908835079a204c026859b0b263d7c45783cd00a601c4191811b0416057a026c053024220d41e68813022e1e5c2cd80110dea0094026808905f20c74249892a82433cfc08bc05316b6104c0e980f507ce045402983b481eb014c43885a307ce2d6c0e9841280a701bc0298059122d02f602c88c681570d6c0c140858fc20aba034c12f10c2315a026c4cf0de20c8a01cc20f009a10fa012c00300720c8402c802510e207c2012c025000600e4190805900820f9c106854700060104008803906420c7401280690b321f9c37983f50826021464e8f690cbd02163798ba500b22bec603821b114901a608a805101e900e601080258b461ee4672800300821bd42f285b907b21082010c003008200842d480b5048600e41f380248073000c43883668043000c010887107ce010401c8059041a079201cc039000600840208121000621c41f3804108320bac15181328073000c010887107ce01041218025804a0c6c15180138486106400984ba804b010402c83268043000c010801b0082090c01c8fa7004900e600180210036151c2694021808213440108ce4804b000c020801b09a60f9c20c84151532004e09983268007000c2d485a50b2e228c78c81fb0dde1a64008894d047a08d409a842f115614d402d8116800701a40098f3f004a08f4034801302c2068c7d385ab0aea0bdc00f80031c1601ac01b83fa804b253403480130b4616642d3890f002200e4042802506fd02160348013121e00442cc85a70b4600e401283810da2072c0e480690026243c00885990b4e168c01c841b010a0f3414e88e513aa275c05587f7125a0c44687408598f2) (ReplayFast.packedGroup 6 0xa6a0bbc01f0c7105c6008885e82b700440ad416f803e06da0b6c0110ec905ae00f8a6e82d300444934165803e104a0b1c01f0615058600f8f8682bf007c37b415780220f7a0a7c0110ad5053600886ba8297007c7ca4143803e1bb209fc01102e101d60088074826f00443f34131803e382a093c0110fb9048600f8e668217007c82c4107803e2d6a07ec01f0e3103e600f8f8280d7007c03540f3803e232a078c01f11c503a600f88fe81c7007c47e40dd803e23ba06bc01f1205033e00f8914819b007c46940c3803e23da05bc01f116102ce00f891e8163007c46140a3803e246a050c01f11f101a600f891c8083007c48c40118022007e0208069003e08f2037cd0113a101a60378069019e007c747406f803e0762034c06900de28b204fc0f70c0a081204ccf790469023600f8a988113012c036c01f1f79019e00789d480cb15242418620805b0b545e1401f803e02cc00f808d00d9007e020802d003e339202bc3fd02960ffa00fc157019e019402c805700de42c48b2801f0db61b4440687e30b7a17042c781710131007e0ab80cd011225ac00f83db00ae1f0c067916500b20194033806f0aba06c41c190370133239c119408982ae007c1ed8057019a1f0c0678e3122ca0164033802d0cc225ac1c183910a0233aa032c05700b2019c01680f301e2028c67290b10c4a055c09f808900ca415c4b54089805a33940ab809900ad01960678f9904c6035202bc05900d2055c02b8089005a134c26181e909e5015e858806500d2055c0678089005a015c26984c3011a27e404f86e303020282044c1e9011200b407c8ce4811b07a407c4089805a33944fc81570da20fa400f4019800e0062038c2cb0f4101a60168ce4801f1784003c025000e0694007800707ce2b34006806f002608f40ec8834801f003c0038069001a0692034c01300de001c2ec83e3001f168c009823d0111001e034808d00b201c479f80131d720eac10e8b1f0016003c136800680e301c402c8f3f00de004c05884851d72088441a8670811b3cfc038801300d20164046848301633ae410e408d80e201a402c85451e7e167c0099087095a187c44f83af1b3e002c2198142801b015c00640719e3601a4009894c80d303a453b8f3680330f9c2a3801300320e7c027c23d041a104a00cc019096a0f9c2cb804f002600442a3848307da01a454c8019096a0f9c074801308260ad4110406988d6151c008808d082d013e00c839d0b520f9c1f884b50022151c02784d9011e105412e832d088613da027ca990a8e004400c8597096a0f9c20c804f0b52004c138404f8aba24ec40a8f78804323dc2128a3880332d6c1f382a300422d6c008854707e202dc00c8070804300641fa83e70022151c1f890db073e001c5ad80210b32037402786d70b82030c26a816d01c601a2038c013047a01c2034c01305f601a2027c0130b322d6c20c80111c9610540e881cb03aa035c3fc80c3009e15ac2fc816d096e13140b280b081bb17dc2a184d901af15fc11d402196b6001c1f8801907ea0f9c2a38fa71b5643842688f8d01ae05b41ae81ce80330fd4010801907e2436c0d7401987e20fd400c402187ea0f9c00885471f4e0fc406e8b5b0042392a06ec3f10a8e3e9c1fa83e701b900661f38b5b0022151c00980211c96105c2e08fa7073a001c08381af073a2d6c24281270546006411c40d787ce00442a3825f1f4e0d241f883f501ae03f41ce8b5b088e058c72540fd87ce151c12f83f101ae0fd47d380dd96b6392c86d81a881af151c1f3825f06920fc400380dd1b7e3e9c00980fd073a2d6c06b804f026e0e9c5b8823d016103f612f83f10a8e36ac7d383e701fa0e447c6833281fb2c7c1f88013006e08b411e841281bb004401e810b088e2d6a003c013000e0484054813106e603f406e86ab0a8e0e7c79088e681fb004c09080070a8e03f41cf814d0cd903f6090801301fa02a2090cf690a8e0d640098e17000e0e5c0138121033200b409a41218026385c0908f21029b08f40ec84128243004c4aa4007872e004c090814d000e19b20a6c0131c3d04ee09883728243048423c806f0022151c7b487d91e6d0486009813106e602a407e812082630b3c62b82d519e5048600980a90f2e1aac78d861f0de2367c4df858f00b60b5c13e831881fb004c06ec483000501c6209816d00e10326358816f0d7102c6133822d0825027642c8281049a41f204cc589115a0692006d03b001900b604c809d01fa01bc00d89ff008207a46ec8a8b151e03e4064802d0ac2373c6ff84c30ba62594187409d8166027405880410036045403380571bb2077436786e303e6028c18180a192ee01bc4a181df13ce0c3c500833d228d027602080b3014102660f482a500db02cc07e8121004e34bc12f803701320fc42a38b1f07ce31842298c2f1aa235140368d4d2192353a04ccd551aa60484697809d07ca009c1b480dd04be14e46178d4504d2026204ecd5104be04840138d2f04d230bc06e8c61013a1bfc3d285111aae40ec6a741218e820104090896b121e3ae2090c3970349046e04d80a8822f0c7c10440fb8122117a07ac31b1541036e2b0856513ad009e0038d2f007a3da46a7848504b1006602a82b3075e0f6c01340079a5e0cec0038d4f0032121401e8b1f042a33942f0823d21d6275200cc03d0026))) (q (q (ReplayFast.packedGroup 6 0x8fc0fb8179017a03042788139145d031e30686130a160624093883b1446277c1aa89bb018705cc3b340c1863a22ec06340b18c1a184c056812701ae3a9c06080e3069e02c2060c0af1d4e014c0918615025e183430980ad0a16062409386930d521ab405e857b14da17b4058835701821854753835506420ac47688177039201ba060c00b047e03047a183cd01e5030639b870f019a0c4c62b840b063a030a05ec6930d5a183408983431d960af418e81c7104502be05b8ea7124a183430980ad024e25643068613015a142c4b0860d0c2602b40c4894b0d5a183430980ad03c20d5c285812711160d3c06086930556250c4ab8355126602bc23480ef12a21c0418e87351da23aac0e38f62815f0d5c4a1835500c224ca056c6ad0d26122c04fc6eb070102767538615025d001e3068613000d014e30a800f00a500462a484830c45001e0038010811f184c0564015802a068203dc003050d007e00f885a80df18c408b40398432068a018c09f19b900be14081b7013900961f985370d71007e00982bb0f2900360de806c800700bc009800d003e000c08a82351ef20a8422080248007007c0178007000600c42a28fa711ae0e5401240318026007c01c8662803f0034018802f000e000c6df82e901b20094037801f0073015467280130cb2231c0d7885c803f001c00d89ff01ee062c2b0801f1c0d00c60128039005e001c047801b031600340098031046a3ae400181af002601ec2a28670811f00340098031046a3ae4017800300f61514070823c80f7001c2d58fa7055901be00387448073004c11e8030801b00e40178003000e01bc00d818b034a0e5c1fa854707e2009c0d48151001900e601c801b00df339400c81a4807300bc003818b19ca00bc003818b000636fc0d283e70a8e0fc4006815103a2053c3988d50801b00bc003810e8007004c018823d005e00e40098031046a165c2d2806f034a0034001406f8092016c56986ef02f500e602a80390349015600c8ce48073165c2d28013006208d47bc8169005e0aec01c8007034e015443f801311d90156009823500aa1b4420780d319ca00641fd80af099900e62d2802f000e004c35581c3019617dc02d81a70b8a023c486849e806300bc08a8ce5003202f2017c025005e1514009807b0a060cbc258861f000e23cc30e8eb31326033c0d3835300de00c401c406f879a08d40378cea8073004c8368038819f00940178545002601ec281832f096218742f888f30e5e00c401f823d046a130c60a821680630094017801300f6140c19788750ada069414b8277027500be01780131326004c09481f90ce100be080835f04f609dc0758013004a001c00c81070f5e00c411e81af015200bc3e2802500f6001c009823d035e041c2028019098a114c24c83eb01fe033c082839907821d7c6a3815d19a5041669b82df18b5033e0098019019e0f0468341018026264c16e80350d3d03ae00980eb115623b40cc835f1f6103ae009807b004a12c4009899303f222aa03dc00700f6002c02c80eb02ca3392075c01303b103860d788aa80f7169c2cc802500f60532069c5c501d5033e0098d1280f7004c11a82d70882069201fc00f006300c415380dd0552033a018c00f02d5002e007800b006205aa005c00b063a1bcc08a8f171092016408080d300f638cc3638f9f020a194c08d8137044619ec14e82990fe619cc33f81d504ea210c070803f0f1504de0058101022a003c01889d51092004c46d8279025e328a08dc10100b2034c06a807a820b197c40f83930c660ee2080c1151092034c02c8105097a0402082c00b001e034c02c8031020a27540098279074504160be810181aa2b9a069c00b063a034c0058013001e00c44ea8fe3020e09a2069c00b0026003c71983cd13aa233c08a8849001e0f344ea800b0026170c06a8ca3097a09e2005c10102360454005860f0c2e06241ca86f308b604da005c00b0202046c00781151326140c3798031070e09e409784ad13aa072c06989bf08b6257a069c6f307020e542e290f101a609dc651400b834a040408d818f0cae056c082888f001610ca082c1010236063c3288657020a0e542df813f02ae152444f8ac0826f26fc3328153049604da0c7c059107d056e02c811b022a1b1c0ad818f0a9201ea0adc11b02020454363815b0cae06ec0d28863070e072429941018d9a1b5c080829f053906ee24184bd01aa0692080cebd0236040424187cd034904060df81bb0236045475c89930be6258c311854900b204bc13c8100837f06ec08d85f3022a1ebc1258247052a19fa0ddc5030229005e16282c7002e426a08dc80d112e04544c98f170de616341c386e103960a7408d8872836f14c414986e0813f2f1c1158d26802300441e4401f803e027a00cc01f00310176008805c836b007c1f1404f803e013a0cdc011033502be00f80ae815b0044056410f803e043a05ac01f0169010e00f8042810b007c04241b3803e0a8a029c01f00a504d600f81348363007c16441af803e0bb20d6c01f0365055600f8154834f007c1214185803e061207bc01f01ed051e00f81468043007c0104083803e020a0acc01f02b1068e00f820c833f007c1374073803e01ca0cac01f04b5064e00f83248317007c268418380220942052c01f0149060600f8b7082ff007c4bc417b8022) (ReplayFast.packedGroup 6 0x3c672800f07e60fd400d80150906121423582691aae354463083e91c8e35146a680710a21005601d8e3b07ea15248758397001e009c1f483f301de0bfc26e8cac801f02ec00783e907e600ec1fa8433004a034c20c81b3007e01040998014801f0fa400e8537017600ac01c80d3001e023c0c2823700660bac18f8436806708dc12a8434805706cc069401d801a036200ad0ed00fa1a0c1de400d8006003400e86cb010600cc00d825f00d6027c00a85c504c10076006801b04be0654161400d803a030c006900500e6039c25580fb0056389403a801b19de0304081402b801a006c45580550902039a006c0c500ea030c00d8cef003a0034229861f0055003602a801b19de097c00e84ab197a003417081cb03aa021c03f804300ea128c31e80c30e661d7c3bf80511c4a187c23680fe80ff0dec2244051801a011416c806d049d003600d8101001a022c06f84f8801b40140808e250186006c677801d04be0034028807f0c8a3cba006c01b19de003408181011c4a01543418857090222aa028c0c3003a006c12f831700a202c46104103803a03bc2c38a68801b040471280c5095601d4229800d01810406061801d02024014039cfed003a030c30f84ab003a030c02a8875049e006c03a84a30c7a33bc65e825f08fe11b442b87330ebe30846738e490efe0b44081854d00864284039410180aa0074061801b00ea128c31e8cef0116187c021845308da1ccc3af877f01ff339c89f903e81cf01d400d80fe81bf12ac03a80de818b031403a80e70945022e65e84ab003a097c45b83710b92079c04540ff9e1233ba07dd13700a9037e00d8cef00aa44dc78440c380ea006c67790070946030c1e280c4818732f402a80c30cb6102432b87d1000e097c02c896b06e20cc419c8ac1072a0a4412b40c3803a1bcc12f808301be12ac71287d1026a0dc412788b705b2010e00d8cd88057128c0618e2308a6118407f802b01f6010c06240ff8b0a215a07dc58501cf0f14797402b803630fc139802b1b1d030e71180c1849e119c251407580ea020e00d82c280eb006c0468d951e5d01ce00d8ce280ab000c713401d81823a9c12f801d014a03ea00ecea70036097c00e807300aa1b2c04184aa80e7006c060801d01863a9c12f8cdb19ba337c00987990eea1c5403983c51781007600d80e71d02097c75380ff02c6057c00d801d00ea0b0a00ec01d0036030467680e708a6337c29e875f0efe33643568ceb19c611ec673846d07b1039e753801b018233b435580e719dd03fe060801b19da1aac6778ea701fe039e07385cb19c903fe35586ad01fe10042418e2681ff32f412f83631d8d030e16882db19ba007466c40c19d4e097c060824f01ee030a060c25f049e3a9c05e80c081ef3a9c72c80c1814a04ba028cea700a22a02020c041084a0302028cea703ce212457c8e9300a22762079c0d919c9013e06d8066801f003c02740ef801e299203fc00f00fd03b600789fe81d7003c0a34021801e0082074c00f02b1039e00788848073003c01c40e3801e067a070c00f08710366007818a81af003c0e640d3801e041a067c00f01d1032e00789668147003c05140a1801e0282034c00f00d103260078a22818f003c4d140c1801e29fa05ec0bd025e02f4243848f0296231205ec001017a03042478487018e02cc26940c7800201ea060c0c11d4e187c57c800a81833da424384d2817b004c2438e2681770b0c1f481b3013d02d62e58cee812f076404b40b3801e27fc05d81548163282444380b2814b003c06380c1000613ec05286eb063a02d406484f8814b031c06080a509f602c405784f9013e032c05e849481970e6c1ce84fb0006298426180cb028205140b640cb8986000c7728773074a1bbc0b840c7818202944558115036a08f2060c0a51d4e121406080c3929a052c11e40c1801e029424280c0814b000c27d80c309222abc0528402818702c4063810d0cce030a063c0b11d4e031c0618163015217f486540c7801e02d43f440c3800613ec20140c1816a33a205ec3630f8902c60018da2815f003c05a401785e6005a056c00f0361027e00781a6813b00140d54091806a04ac052816f011f225405c85c280bb1c1c20f4053800201361f080f8803301645f6804d17d600645f98bf10b9608f40ec8066809b0e5c1e14007811e014c02680071d7a3a444aa40078642002c329804d011e000c0dc845b208a027400381a700ba1902047c091000e184c3068127018e069a029c08f00a602462ca865b013d014e36b808f2076014c0d2408f81be184c30a8ebd00a60e7c0d240538dd61c2435b87c3011d013602686ad0c2a3a9c0978c5900a63a9c048404d80a602bc0918ea70c2a04bc05680b1018e030c026834d017a0c3462b865b18f902f63068613015a142c0938ea70d5a26144c080bd14da0302026cea712ee0d544b880c700a6048c02640c38162183430980ad0a16049c1ab834f0186075c0738355017a28b453683cc818f002c1aa805a818702b405780b106ae0d3c063860d0c26142c06189ff06aa002c4ea80cb0221030e05880ad015e0d5c1a780c7017e014c091860d0c26142c09386ad0556030c06580cf01a6030453680bd13d60d544e440d393860d544f340cf861a102a065c0bf06ee3a9c04280ad0b5a1ab438587110e6a1c14144828b01da)) (q (ReplayFast.packedGroup 6 0x27ca00ec0011131006e00081148033000406c4017800225da009c0010285004600080f0801f0004501400b8002279a004c001140100164a18001800a000402c803117a9001600580010012014c1e6803f004208ac1148019002e001405e80590046036c02f8bb306d600b4013400980160004676804f01b6008c0518061001e2f02002c0050012004c005800100220054462883f08f20c541e68067009e43ac6764011800a0024005800100aa0072007c00b000233b43c1804e8013002c0008009002a0c0402c80968013002c000800503b2013c01d400580b200060028003050600240008015046e20fc462847900350026001828300f20002002c0050002005409a883e800b00140008135002a00d411e88c508f21efc03a806500e614340144005800204d411b4001800a00bc000800f001208dc03b801100a2006e1f482b2802301dc31782550a0900260178001001e02345fb4001805e0014001801b21d6002c1418281004a1a24028802b046e01dc5fe805b1ef2157400882b30f7e03bc7308f6500c60004004402b80a2002c00182830d12152414080372076029c02b858103062fdc005905100d601bc4794025800a00940158434804b00bc002801b007a000c141802f000a06040468045007210f4012402f800a000c00d800b034a2254025823102de04c433c8283005e2adc1bd81ec800b08f40bf823d036a000c11a801b001600141408283034a0e841fe84030132157475c8f6507ae3ad425484a7015206440ba8bdf067e0df40ed403d80060a0c021862e80730604023816f001607140d6402f8462000c141800b0081006e00d800b005e231c0848ce8805f006c3f4903b19d100ae001802e803713e40ff801b00061fa405d82810d6600ac11b84b9033a01c416286e100ca0df446a402b8fd202346cd401b9156336c11e8039000605fc0b788388017006c005803c80370c8400d80031a2a336c015823d1a2601fc0da85cd026a343c3ac8f7909421f3422e80ee80370124034801b0ec60d7c11e816f026a0b1443d40498ec60d7c001802b047a0484024817f00da0a0429085190af6046403d407f847a05fc141407d800e1e9a02ac2ef064500be141837b06f20d7c017831b00a900e644e8c52805708d401c40018056000201fc285007d01ee142897c80eb0a5c000407384060002038c285128101be14288a080db0a14401406b81aa0002034d17b00010196147800080c7091c000405f81c62ecc065811d018d016e02d82450b6a0f1c5d9845917a5016e6308d4d08b23542018c03100390046009865b04820274008800700c90156179803880a7002c02740518492001c431404382de04840c08047008a010c28d85fd073e12542778149015d010e1bc820680830484001836d11e628d44018f9f0d6e069201cc3cd0039008678b8000803b0164499801d0042017c066402180062c64033401d830a3392004c0a3014201a400480ce8003000c02089bb019200740008a1b007201445138a2510b61ba44a586011d4e25ec08f8021141500e602180390002286c06e80411376014c3b1894b063628940f181230ec2282a01cc0011436007406e80c906960d841b1835f12f6289c4ef809509ce049430481870e423c1a000c01d01ba032401c89df00020d841b1897b144e078404a87cb0b5e28847818a188003016c00e80390002277c06e800300aa25ec04a83571889016e01c89df003a03240018587144e13ec0dc4055803a00e400081e702ce039201cc01d007219f400e835f008226ec01c8677144e014c18d8a0b0ec628944a5812d12f500e600e803903ce25ec02089bb003a0d7c3b18a251296014c18d8a0b025a289a029c01d12960d7c001827f049a264c78c837f070225ec51381c70d9a02ac1a280350136204200ec94b003a289c00e8051142201044dd8003144a00344ef83d306da282c753827f057225ec11f8c8f069e405c1954051808226ec5138355008500760068681008226ec00e81e713be264c8088052803b02144bd801d00a1014e02089bb0636181a028ca250d0201044dd860700430c6c026401d942203243738003008226ec1909011038e072409e811d1436008400e842700de0adc3e28f2b09be1394510819b0c2e350a026c11d062e0082020c2190081010e00689de808300fc01ec05905850086687801518ad006e056830d0041005601e801501d600f400a811503260c8418d80bd003603dc02d800d1ea601b40748093061202dc0708c4e802b000c00a828300f644dc2e18402807b0b0c04482650e9900ee54e8d128063018403180b6804f349c018804e804b459c2e18197090a00f430d40238c86009a00fc0010f3d006e029804d02163b02000c001022a00340794001803608f40ca80008037004c0578ced00363392000c025004600ec000818d003e00340598f6103fd00ee76080258076009407c816101020cd41a3402580760b7401d838108121b34012403b82c60c6c8d880af03fe2a84270402582c60094057831b154246c42704025804a034407e823c804b007c1bf81c7068e28d41c4401f9d4e007c08a8024803f0d8c00f86ef02c62b5c07a8380807319d47454033855616c439c8fb7051500ae30c86110bf5009e2b3804e804b003406b401d92960c34505401b801a03b42e880b4802b02e4048812e801f) (ReplayFast.packedGroup 3 0x340088013004a0034003831b0002000c002800f0012002c0f18ea70dd204e431580170382047401087570c02009a003c001000600340158004800300341908af9000600140078007004e0004186801a8007009400a8003119e33a400ac01900520c6c190801518a60034002801d023a007c00b4019803201a4006800500160c340118cda803300340028025001a00641558033017e0172012c00d004900ae004800f009a0dbc00b401b801e01f40054013801a006c02c80131781000600082b080530004057401f8002007a013c0010149009600080ec8047000404940218002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29726 : (runProg 6 (evenMask 217) (s29726,get4 s29726 0) p29726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h36 h44 h48 h76 h82 h88 h90 h96 h100 h102 h104 h112 h116
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4118 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R (R Z5413 u48 48) u112 112),Z948,Z948⟩,⟨(R u102 Z1975 102),Z6852,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2965,(R (R Z7825 u44 44) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z225 65),Z4672,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z5871 u48 48) u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2175,(R Z7094 u88 88),Z2175,Z2175⟩,Z3177⟩,⟨⟨(R u1 Z411 1),Z4848,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1389 u95 95),(R (R Z6211 u18 18) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2397 u112 112),(R (R Z7225 u18 18) u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,Z3392⟩,⟨⟨Z692,(R (R Z5123 u48 48) u112 112),Z692,Z692⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),Z6607,(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨(R u113 Z2745 113),Z7422,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4182,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z978,(R (R Z5499 u48 48) u112 112),Z978,Z978⟩,⟨(R u36 Z2037 36),(R (R (R Z6903 u18 18) u82 82) u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R Z3015 u90 90)⟩,⟨⟨Z276,Z4732,Z276,Z276⟩,⟨Z1183,(R Z6004 u104 104),Z1183,Z1183⟩,⟨Z2217,(R (R Z7155 u104 104) u116 116),Z2217,Z2217⟩,Z3216⟩,⟨⟨(R u26 Z473 26),(R Z4904 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u96 Z1438 96),(R Z6339 u116 116),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u113 Z2530 113),(R (R Z7242 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3458⟩,⟨⟨Z715,(R (R Z5189 u48 48) u112 112),Z715,Z715⟩,⟨Z1765,(R (R Z6679 u44 44) u116 116),Z1765,Z1765⟩,⟨Z2794,(R (R Z7534 u44 44) u88 88),Z2794,Z2794⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4300 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z5683 u48 48) u112 112),Z1025,Z1025⟩,⟨Z2116,(R Z6955 u88 88),Z2116,Z2116⟩,Z3068⟩,⟨⟨(R u15 Z309 15),Z4761,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R Z6083 u44 44),Z1277,Z1277⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R (R Z7188 u18 18) u82 82) u88 88),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z551 79),(R Z4946 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1494 u95 95),Z6447,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2547 49),(R (R Z7263 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3564⟩,⟨⟨(R u15 Z735 15),Z5221,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1830 36),(R (R (R Z6750 u18 18) u82 82) u88 88),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u127 Z2849 127),(R Z7645 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4498 u48 48) u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1078,Z5840,Z1078,Z1078⟩,⟨Z2153,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2153,Z2153⟩,(R Z3119 u116 116)⟩,⟨⟨Z359,Z4791,Z359,Z359⟩,⟨(R u26 Z1307 26),Z6167,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2354,(R (R (R Z7206 u18 18) u82 82) u88 88),Z2354,Z2354⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨Z643,(R (R (R Z5051 u48 48) u76 76) u112 112),Z643,Z643⟩,⟨(R u96 Z1529 96),(R Z6551 u44 44),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u36 Z2664 36),(R (R (R Z7285 u18 18) u44 44) u82 82),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3635⟩,⟨⟨(R u15 Z760 15),Z5324,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1911,(R Z6797 u88 88),Z1911,Z1911⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7753 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4130,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,Z5417,Z952,Z952⟩,⟨Z1990,(R Z6865 u104 104),Z1990,Z1990⟩,⟨(R u26 Z2984 26),(R Z7836 u44 44),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z233 65),Z4692,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1153,Z5960,Z1153,Z1153⟩,⟨Z2179,(R Z7115 u116 116),Z2179,Z2179⟩,Z3199⟩,⟨⟨(R u65 Z437 65),Z4887,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z6219 u18 18) u82 82),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7230 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3399⟩,⟨⟨Z697,Z5137,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6615,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),(R (R Z7507 u44 44) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3721⟩⟩,⟨⟨⟨Z35,Z4202,Z35,Z35⟩,⟨Z988,Z5506,Z988,Z988⟩,⟨Z2083,(R (R Z6907 u18 18) u82 82),Z2083,Z2083⟩,(R u63 Z3024 63)⟩,⟨⟨Z284,(R Z4736 u76 76),Z284,Z284⟩,⟨Z1189,(R Z6012 u44 44),Z1189,Z1189⟩,⟨Z2224,(R (R Z7164 u44 44) u116 116),Z2224,Z2224⟩,Z3220⟩,⟨⟨Z503,(R Z4919 u76 76),Z503,Z503⟩,⟨Z1467,(R Z6368 u88 88),Z1467,Z1467⟩,⟨(R u113 Z2534 113),(R (R Z7246 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨Z719,Z5193,Z719,Z719⟩,⟨Z1810,Z6695,Z1810,Z1810⟩,⟨(R u102 Z2799 102),(R (R Z7548 u88 88) u104 104),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4354 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1052,(R (R Z5702 u48 48) u112 112),Z1052,Z1052⟩,⟨Z2125,Z6997,Z2125,Z2125⟩,(R Z3094 u44 44)⟩,⟨⟨(R u79 Z328 79),Z4768,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1285 u90 90),(R (R Z6104 u18 18) u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,(R (R Z7192 u18 18) u82 82),Z2300,Z2300⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z562 u76 76),(R Z4951 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1499 u95 95),Z6460,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2575 113),(R (R Z7270 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3574⟩,⟨⟨(R u79 Z743 79),(R (R Z5254 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6754 u18 18) u82 82),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2859,(R Z7657 u116 116),Z2859,Z2859⟩,Z3876⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4508,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1085,(R (R Z5849 u48 48) u112 112),Z1085,Z1085⟩,⟨Z2163,(R (R (R Z7050 u18 18) u82 82) u116 116),Z2163,Z2163⟩,(R u63 Z3127 63)⟩,⟨⟨Z372,Z4798,Z372,Z372⟩,⟨(R u26 (R Z1314 u18 18) 26),(R (R Z6184 u18 18) u82 82),(R u26 (R Z1314 u18 18) 26),(R u26 (R Z1314 u18 18) 26)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R (R (R Z7210 u18 18) u44 44) u82 82) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z648 79),(R Z5056 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,Z6563,Z1536,Z1536⟩,⟨Z2700,(R (R Z7289 u18 18) u82 82),Z2700,Z2700⟩,Z3654⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5351,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1957 102),(R (R Z6803 u88 88) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2912,(R Z7767 u116 116),Z2912,Z2912⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4142,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z965,(R (R Z5450 u48 48) u112 112),Z965,Z965⟩,⟨Z2016,(R (R Z6875 u44 44) u116 116),Z2016,Z2016⟩,Z2997⟩,⟨⟨Z244,(R (R Z4710 u48 48) u112 112),Z244,Z244⟩,⟨Z1168,(R Z5976 u88 88),Z1168,Z1168⟩,⟨Z2183,Z7128,Z2183,Z2183⟩,Z3208⟩,⟨⟨(R u65 Z447 65),(R (R Z4894 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z6227 u18 18) u82 82),Z1404,Z1404⟩,⟨(R u49 Z2510 49),(R (R Z7234 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3436⟩,⟨⟨Z705,Z5176,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6648 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2779 u38 38),(R Z7521 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4242,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R (R Z5628 u48 48) u112 112),Z1004,Z1004⟩,⟨Z2104,(R (R Z6911 u18 18) u82 82),Z2104,Z2104⟩,(R u127 Z3049 127)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1198,Z6024,Z1198,Z1198⟩,⟨Z2235,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2235,Z2235⟩,Z3224⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4932 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R Z6384 u44 44) u88 88),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R (R (R Z7252 u18 18) u44 44) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3515⟩,⟨⟨Z723,(R (R Z5204 u48 48) u112 112),Z723,Z723⟩,⟨(R Z1815 u100 100),Z6727,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),(R Z7556 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4454 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R (R Z5819 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2135,(R (R Z7038 u18 18) u82 82),Z2135,Z2135⟩,Z3100⟩,⟨⟨(R u79 Z340 79),Z4777,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1291 26),Z6139,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2329,(R (R Z7198 u18 18) u82 82),Z2329,Z2329⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u26 Z1507 26),Z6527,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2609 49),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3589⟩,⟨⟨(R u79 Z748 79),(R (R Z5303 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z6759 u18 18) u44 44) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,(R (R Z7679 u44 44) u116 116),Z2878,Z2878⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4636 u48 48) u112 112),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1092,(R (R Z5857 u48 48) u112 112),Z1092,Z1092⟩,⟨Z2167,Z7070,Z2167,Z2167⟩,(R u127 Z3152 127)⟩,⟨⟨Z380,Z4810,Z380,Z380⟩,⟨Z1366,(R (R Z6195 u18 18) u82 82),Z1366,Z1366⟩,⟨Z2380,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2380,Z2380⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z659 79),(R (R Z5069 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1551 u90 90),(R Z6576 u104 104),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2727 113),(R Z7311 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3666⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5393 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1967 102),(R Z6826 u116 116),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2940 113),(R (R Z7788 u44 44) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4174 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R (R Z5484 u48 48) u112 112),Z970,Z970⟩,⟨(R Z2027 u104 104),(R (R Z6884 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3008⟩,⟨⟨(R Z270 u38 38),(R (R Z4718 u48 48) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5991,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2187,Z7151,Z2187,Z2187⟩,Z3212⟩,⟨⟨Z455,(R (R Z4900 u48 48) u112 112),Z455,Z455⟩,⟨Z1414,Z6256,Z1414,Z1414⟩,⟨(R u113 Z2526 113),(R (R Z7238 u18 18) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3451⟩,⟨⟨Z710,Z5185,Z710,Z710⟩,⟨(R Z1737 u38 38),(R Z6663 u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2789 102),(R Z7527 u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4290,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5647 u48 48) u112 112),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2110,(R (R Z6915 u18 18) u82 82),Z2110,Z2110⟩,(R u127 Z3057 127)⟩,⟨⟨(R u102 Z293 102),Z4751,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u26 Z1236 26),Z6059,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2240,(R (R (R Z7181 u18 18) u82 82) u104 104),Z2240,Z2240⟩,Z3228⟩,⟨⟨(R u15 Z518 15),(R Z4937 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1482,Z6411,Z1482,Z1482⟩,⟨(R u49 Z2542 49),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨(R u15 Z730 15),Z5209,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u36 Z1822 36),Z6739,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2840 127),(R (R Z7560 u44 44) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3860⟩⟩,⟨⟨⟨Z146,Z4466,Z146,Z146⟩,⟨Z1072,(R (R Z5833 u48 48) u112 112),Z1072,Z1072⟩,⟨Z2143,(R (R Z7042 u18 18) u82 82),Z2143,Z2143⟩,Z3110⟩,⟨⟨(R u79 Z346 79),Z4783,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1298 26),(R Z6152 u44 44),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2344,(R (R (R Z7202 u18 18) u82 82) u88 88),Z2344,Z2344⟩,(R u127 Z3255 127)⟩,⟨⟨Z618,(R (R (R Z5032 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨(R u26 Z1518 26),Z6540,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u113 Z2634 113),(R (R (R Z7280 u18 18) u82 82) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3596⟩,⟨⟨(R u79 Z755 79),(R (R Z5309 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1900 102),(R (R Z6763 u18 18) u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2884,Z7740,Z2884,Z2884⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4656,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1112,(R (R Z5864 u48 48) u112 112),Z1112,Z1112⟩,⟨Z2171,(R Z7085 u88 88),Z2171,Z2171⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4835,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1375,(R (R Z6203 u18 18) u82 82),Z1375,Z1375⟩,⟨Z2384,(R (R Z7218 u18 18) u82 82),Z2384,Z2384⟩,Z3321⟩,⟨⟨Z679,Z5085,Z679,Z679⟩,⟨(R u96 Z1644 96),(R Z6584 u44 44),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2738 113),(R Z7398 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3684⟩,⟨⟨Z922,Z5402,Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6843 u44 44),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2953 113),(R Z7819 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4120 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z949,(R (R Z5414 u48 48) u112 112),Z949,Z949⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6853 u116 116),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2977,(R (R Z7826 u44 44) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4678 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5872,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2176,Z7098,Z2176,Z2176⟩,Z3194⟩,⟨⟨(R u1 Z415 1),(R (R Z4879 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1390 u95 95),(R (R Z6212 u18 18) u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2401,(R (R Z7226 u18 18) u82 82),Z2401,Z2401⟩,Z3394⟩,⟨⟨Z694,Z5126,Z694,Z694⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6608,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2750,(R (R Z7471 u104 104) u116 116),Z2750,Z2750⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4184,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R Z5503 u48 48) u112 112),Z979,Z979⟩,⟨Z2040,(R (R Z6904 u18 18) u82 82),Z2040,Z2040⟩,(R Z3016 u90 90)⟩,⟨⟨(R u102 Z277 102),(R Z4733 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1185,Z6007,Z1185,Z1185⟩,⟨Z2218,(R Z7156 u104 104),Z2218,Z2218⟩,Z3217⟩,⟨⟨(R u26 Z475 26),(R Z4905 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6359 u88 88),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2531 113),(R (R (R Z7243 u18 18) u44 44) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3460⟩,⟨⟨Z716,Z5190,Z716,Z716⟩,⟨(R u36 Z1770 36),(R (R Z6680 u44 44) u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2795 102),(R (R Z7536 u88 88) u116 116),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4302,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1046,(R (R Z5689 u48 48) u112 112),Z1046,Z1046⟩,⟨Z2119,(R Z6985 u104 104),Z2119,Z2119⟩,Z3071⟩,⟨⟨(R u15 Z315 15),(R (R Z4764 u48 48) u112 112),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,Z6087,Z1280,Z1280⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7189 u18 18) u82 82),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4948 u48 48) u76 76) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1495 u95 95),Z6455,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7264 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3566⟩,⟨⟨(R u15 Z737 15),(R (R Z5243 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1831 36),(R (R Z6751 u18 18) u82 82),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2850 127),(R Z7647 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4500 u48 48) u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1079,(R (R Z5843 u48 48) u112 112),Z1079,Z1079⟩,⟨Z2154,(R (R Z7047 u18 18) u82 82),Z2154,Z2154⟩,(R Z3121 u116 116)⟩,⟨⟨Z365,(R (R Z4795 u48 48) u112 112),Z365,Z365⟩,⟨(R u26 (R Z1309 u18 18) 26),(R (R Z6172 u18 18) u82 82),(R u26 (R Z1309 u18 18) 26),(R u26 (R Z1309 u18 18) 26)⟩,⟨Z2355,(R (R (R Z7207 u18 18) u82 82) u88 88),Z2355,Z2355⟩,Z3264⟩,⟨⟨(R u79 Z645 79),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u96 Z1530 96),(R Z6552 u44 44),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2665,(R (R (R Z7286 u18 18) u44 44) u82 82),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R u15 Z763 15),Z5325,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R (R Z6799 u88 88) u104 104),Z1923,Z1923⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7754 u44 44),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z5439 u48 48) u112 112),Z960,Z960⟩,⟨Z2001,(R (R Z6866 u104 104) u116 116),Z2001,Z2001⟩,⟨Z2986,(R (R Z7846 u44 44) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4694 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1154,(R (R Z5963 u18 18) u82 82),Z1154,Z1154⟩,⟨Z2180,Z7116,Z2180,Z2180⟩,Z3200⟩,⟨⟨(R u65 Z440 65),Z4888,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),(R (R Z6220 u18 18) u82 82),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3432⟩,⟨⟨Z702,(R (R Z5168 u48 48) u112 112),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2776 u38 38),(R (R Z7509 u88 88) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5507,Z989,Z989⟩,⟨Z2084,(R (R Z6908 u18 18) u82 82),Z2084,Z2084⟩,(R u63 Z3025 63)⟩,⟨⟨Z285,(R Z4738 u76 76),Z285,Z285⟩,⟨Z1192,Z6015,Z1192,Z1192⟩,⟨Z2225,(R Z7166 u44 44),Z2225,Z2225⟩,Z3221⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4921 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1468,(R Z6372 u88 88),Z1468,Z1468⟩,⟨(R u113 Z2535 113),(R (R Z7247 u18 18) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3498⟩,⟨⟨Z720,Z5195,Z720,Z720⟩,⟨(R Z1812 u100 100),(R Z6703 u116 116),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2801,(R (R (R Z7549 u88 88) u104 104) u116 116),Z2801,Z2801⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4356 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1053,(R (R Z5703 u48 48) u112 112),Z1053,Z1053⟩,⟨Z2131,(R (R Z7017 u44 44) u104 104),Z2131,Z2131⟩,(R Z3095 u44 44)⟩,⟨⟨(R u79 Z331 79),Z4769,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1286 u90 90),Z6123,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2326,(R (R Z7193 u18 18) u82 82),Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨Z579,(R (R (R Z4962 u48 48) u76 76) u112 112),Z579,Z579⟩,⟨Z1500,(R Z6476 u44 44),Z1500,Z1500⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7271 u18 18) u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3575⟩,⟨⟨(R u79 Z744 79),(R (R Z5288 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R (R Z6755 u18 18) u82 82),Z1871,Z1871⟩,⟨Z2871,(R (R Z7668 u44 44) u104 104),Z2871,Z2871⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4510,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,Z5850,Z1086,Z1086⟩,⟨Z2164,(R (R Z7051 u18 18) u82 82),Z2164,Z2164⟩,(R u63 Z3128 63)⟩,⟨⟨Z375,Z4800,Z375,Z375⟩,⟨Z1343,(R (R Z6188 u18 18) u82 82),Z1343,Z1343⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z7211 u18 18) u82 82) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z656 79),Z5057,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u96 Z1540 96),Z6564,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2706 49),(R (R (R Z7290 u18 18) u82 82) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3658⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5359 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1958 102),Z6819,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2920 49),(R (R Z7777 u44 44) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4144,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z966,Z5451,Z966,Z966⟩,⟨Z2022,(R Z6878 u116 116),Z2022,Z2022⟩,Z3002⟩,⟨⟨Z247,(R (R Z4712 u48 48) u112 112),Z247,Z247⟩,⟨Z1171,Z5980,Z1171,Z1171⟩,⟨Z2184,(R Z7132 u44 44),Z2184,Z2184⟩,Z3209⟩,⟨⟨(R u65 Z449 65),Z4895,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1408 26),(R (R Z6228 u18 18) u82 82),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2518 49),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437⟩,⟨⟨Z707,(R (R Z5179 u48 48) u112 112),Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6655 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2782 102),(R Z7522 u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4262,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5634 u48 48) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2107,(R (R (R Z6912 u18 18) u44 44) u82 82),Z2107,Z2107⟩,(R u127 Z3050 127)⟩,⟨⟨(R u102 Z289 102),(R Z4748 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1201,Z6031,Z1201,Z1201⟩,⟨Z2236,(R (R Z7176 u18 18) u82 82),Z2236,Z2236⟩,Z3225⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4933 u48 48) u76 76) u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z6391 u88 88) u116 116),Z1479,Z1479⟩,⟨(R u113 Z2539 113),(R (R (R Z7254 u18 18) u82 82) u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3517⟩,⟨⟨(R u15 Z726 15),Z5205,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1817,(R (R Z6731 u18 18) u82 82),Z1817,Z1817⟩,⟨(R u63 Z2826 63),(R (R Z7557 u44 44) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4456 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1064,(R (R Z5824 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2136,(R (R (R Z7039 u18 18) u82 82) u88 88),Z2136,Z2136⟩,Z3101⟩,⟨⟨(R u79 Z341 79),(R (R Z4780 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1292 26),(R Z6144 u104 104),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2339,(R (R (R Z7199 u18 18) u82 82) u116 116),Z2339,Z2339⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z589 u44 44),(R Z4988 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,Z6535,Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7275 u18 18) u82 82) u104 104) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3591⟩,⟨⟨(R u79 Z750 79),Z5304,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1896 u38 38),(R (R Z6760 u18 18) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2880,(R Z7734 u104 104),Z2880,Z2880⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4644,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1096,(R (R Z5858 u48 48) u112 112),Z1096,Z1096⟩,⟨Z2168,Z7071,Z2168,Z2168⟩,(R u127 Z3153 127)⟩,⟨⟨Z390,Z4811,Z390,Z390⟩,⟨Z1369,(R (R Z6196 u18 18) u82 82),Z1369,Z1369⟩,⟨Z2381,(R (R Z7215 u18 18) u82 82),Z2381,Z2381⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u79 Z660 79),Z5070,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6579,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2731 113),(R Z7319 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3680⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5399 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1968 102),Z6827,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2943 113),(R Z7789 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4175 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,(R (R Z5490 u48 48) u112 112),Z975,Z975⟩,⟨(R Z2028 u104 104),Z6890,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3012⟩,⟨⟨(R Z272 u38 38),(R (R Z4720 u48 48) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5995,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2188,(R Z7152 u104 104),Z2188,Z2188⟩,Z3213⟩,⟨⟨Z459,Z4901,Z459,Z459⟩,⟨(R u96 Z1425 96),Z6311,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2527 113),(R (R Z7239 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩,⟨⟨Z711,Z5186,Z711,Z711⟩,⟨(R u102 Z1755 102),Z6667,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2791 102),(R (R Z7528 u88 88) u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4297 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5648 u48 48) u112 112),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2112,(R (R Z6916 u18 18) u82 82),Z2112,Z2112⟩,(R u127 Z3061 127)⟩,⟨⟨Z294,Z4752,Z294,Z294⟩,⟨(R u26 Z1238 26),Z6063,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2241,(R (R (R Z7183 u18 18) u44 44) u82 82),Z2241,Z2241⟩,Z3229⟩,⟨⟨(R u15 Z519 15),(R Z4939 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1483,(R Z6431 u44 44),Z1483,Z1483⟩,⟨(R u49 Z2543 49),(R (R (R Z7260 u18 18) u44 44) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3545⟩,⟨⟨(R u15 Z731 15),(R (R Z5218 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1824 36),(R Z6745 u116 116),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2841 127),(R (R Z7561 u88 88) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3861⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4468,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1074,(R (R Z5834 u48 48) u112 112),Z1074,Z1074⟩,⟨Z2144,(R (R Z7043 u18 18) u82 82),Z2144,Z2144⟩,Z3113⟩,⟨⟨Z349,Z4784,Z349,Z349⟩,⟨(R u26 Z1300 26),(R Z6159 u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2345,(R (R (R Z7203 u18 18) u82 82) u88 88),Z2345,Z2345⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1519 26),(R Z6544 u104 104),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2635 113),(R (R Z7282 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3613⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5310,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1901 102),(R Z6793 u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2885,(R (R Z7749 u44 44) u104 104),Z2885,Z2885⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4658 u48 48) u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1122,(R (R Z5865 u48 48) u112 112),Z1122,Z1122⟩,⟨Z2172,(R (R Z7088 u88 88) u104 104),Z2172,Z2172⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4836,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1376,(R (R Z6204 u18 18) u82 82),Z1376,Z1376⟩,⟨(R u102 Z2391 102),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3324⟩,⟨⟨Z689,(R (R Z5098 u48 48) u112 112),Z689,Z689⟩,⟨(R u96 Z1645 96),Z6587,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2739 113),(R (R Z7406 u44 44) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩,⟨⟨Z939,(R (R Z5404 u48 48) u112 112),Z939,Z939⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6845 u116 116),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z7822 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4110 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4126,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z950,Z5415,Z950,Z950⟩,⟨Z1977,Z6855,Z1977,Z1977⟩,⟨(R u26 Z2978 26),(R Z7829 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4680 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z5955,Z1129,Z1129⟩,⟨Z2177,(R Z7102 u44 44),Z2177,Z2177⟩,Z3195⟩,⟨⟨(R u1 Z426 1),(R (R Z4885 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R (R (R Z6215 u18 18) u44 44) u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7227 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395⟩,⟨⟨Z695,(R (R Z5134 u48 48) u112 112),Z695,Z695⟩,⟨(R u96 (R (R Z1656 u88 88) u95 95) 96),(R Z6611 u44 44),(R u96 (R (R Z1656 u88 88) u95 95) 96),(R u96 (R (R Z1656 u88 88) u95 95) 96)⟩,⟨Z2753,(R Z7490 u88 88),Z2753,Z2753⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4188,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R (R Z5504 u48 48) u112 112),Z980,Z980⟩,⟨(R u36 Z2049 36),(R (R Z6905 u18 18) u82 82),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u102 Z282 102),(R Z4734 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1186,Z6008,Z1186,Z1186⟩,⟨Z2219,(R Z7157 u104 104),Z2219,Z2219⟩,Z3218⟩,⟨⟨(R u26 Z478 26),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1447,(R Z6360 u88 88),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R (R Z7244 u18 18) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3462⟩,⟨⟨Z717,Z5191,Z717,Z717⟩,⟨Z1808,(R Z6684 u44 44),Z1808,Z1808⟩,⟨(R u102 Z2796 102),(R Z7545 u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1048,(R (R Z5694 u48 48) u112 112),Z1048,Z1048⟩,⟨Z2121,Z6990,Z2121,Z2121⟩,Z3086⟩,⟨⟨(R u15 Z318 15),Z4765,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1282 u90 90),(R Z6091 u116 116),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7190 u18 18) u82 82),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z556 79),(R Z4949 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1496 u95 95),Z6456,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2572 113),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3569⟩,⟨⟨(R u15 Z741 15),Z5244,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1834 36),(R (R Z6752 u18 18) u82 82),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2852 127),(R Z7649 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3874⟩⟩,⟨⟨⟨Z173,Z4502,Z173,Z173⟩,⟨Z1080,(R (R Z5847 u48 48) u112 112),Z1080,Z1080⟩,⟨Z2155,(R (R (R Z7048 u18 18) u44 44) u82 82),Z2155,Z2155⟩,(R Z3122 u116 116)⟩,⟨⟨Z366,Z4796,Z366,Z366⟩,⟨(R u26 (R Z1310 u18 18) 26),(R (R Z6175 u18 18) u82 82),(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2358,(R (R (R (R Z7208 u18 18) u82 82) u88 88) u104 104),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,Z6555,Z1534,Z1534⟩,⟨(R u36 Z2666 36),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3639⟩,⟨⟨(R u79 Z786 79),Z5326,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1955 102),(R (R Z6801 u44 44) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7760 u44 44) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5440,Z961,Z961⟩,⟨Z2002,(R Z6867 u104 104),Z2002,Z2002⟩,⟨Z2992,(R (R Z7847 u44 44) u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4696 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1155,(R (R Z5964 u18 18) u82 82),Z1155,Z1155⟩,⟨Z2181,Z7117,Z2181,Z2181⟩,Z3201⟩,⟨⟨(R u65 Z441 65),(R (R Z4890 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1397 26),(R (R (R Z6223 u18 18) u82 82) u116 116),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7232 u18 18) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3433⟩,⟨⟨Z703,(R (R Z5174 u48 48) u112 112),Z703,Z703⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6632 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2777 u38 38),(R (R Z7515 u88 88) u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4238 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,Z5508,Z990,Z990⟩,⟨Z2089,(R (R Z6909 u18 18) u82 82),Z2089,Z2089⟩,(R u63 Z3037 63)⟩,⟨⟨(R u102 Z286 102),(R Z4739 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1194,(R Z6019 u116 116),Z1194,Z1194⟩,⟨Z2229,Z7169,Z2229,Z2229⟩,Z3222⟩,⟨⟨(R Z507 u76 76),(R Z4922 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1469,(R (R Z6376 u88 88) u104 104),Z1469,Z1469⟩,⟨(R u113 Z2536 113),(R (R Z7248 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3501⟩,⟨⟨Z721,Z5200,Z721,Z721⟩,⟨(R Z1813 u100 100),(R (R Z6714 u18 18) u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R (R Z7551 u88 88) u104 104),Z2806,Z2806⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4424,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1057,(R (R Z5704 u48 48) u112 112),Z1057,Z1057⟩,⟨Z2133,(R Z7018 u104 104),Z2133,Z2133⟩,(R Z3096 u44 44)⟩,⟨⟨(R u79 Z334 79),Z4771,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1287,Z6135,Z1287,Z1287⟩,⟨Z2327,(R (R (R Z7195 u18 18) u82 82) u104 104),Z2327,Z2327⟩,(R u127 Z3248 127)⟩,⟨⟨Z586,(R Z4963 u76 76),Z586,Z586⟩,⟨(R u26 Z1505 26),(R Z6483 u116 116),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2597 49),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3578⟩,⟨⟨(R u79 Z746 79),(R (R Z5294 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z6757 u18 18) u82 82) u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2872,(R Z7669 u104 104),Z2872,Z2872⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4512,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1090,Z5851,Z1090,Z1090⟩,⟨Z2165,(R (R Z7052 u18 18) u82 82),Z2165,Z2165⟩,(R u63 Z3140 63)⟩,⟨⟨Z377,Z4801,Z377,Z377⟩,⟨Z1362,(R (R Z6191 u18 18) u82 82),Z1362,Z1362⟩,⟨(R Z2373 u38 38),(R (R (R (R Z7212 u18 18) u82 82) u88 88) u116 116),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z657 79),Z5058,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u96 Z1541 96),Z6568,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u49 Z2707 49),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),(R Z6822 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2921 49),(R (R Z7779 u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4164,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5452,Z967,Z967⟩,⟨(R Z2024 u104 104),(R Z6881 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3003⟩,⟨⟨Z261,(R (R Z4714 u48 48) u112 112),Z261,Z261⟩,⟨Z1174,Z5984,Z1174,Z1174⟩,⟨Z2185,(R Z7134 u116 116),Z2185,Z2185⟩,Z3210⟩,⟨⟨(R u65 Z450 65),(R (R Z4898 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1409 26),(R (R Z6231 u18 18) u82 82),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2524 49),(R (R Z7236 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩,⟨⟨Z708,(R (R Z5183 u48 48) u112 112),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6656 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2783,(R (R Z7524 u88 88) u104 104),Z2783,Z2783⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4266,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5639 u48 48) u112 112),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2108,(R (R Z6913 u18 18) u82 82),Z2108,Z2108⟩,(R u127 Z3051 127)⟩,⟨⟨(R u102 Z291 102),(R Z4749 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1203 u32 32),(R (R Z6036 u18 18) u82 82),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2237,(R (R Z7177 u18 18) u82 82),Z2237,Z2237⟩,Z3226⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4934 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R Z6395 u88 88),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R Z7255 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨(R u15 Z727 15),Z5206,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1819 36),(R Z6734 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2834 127),(R (R (R Z7558 u44 44) u88 88) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4458,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1070,(R (R Z5828 u48 48) u112 112),Z1070,Z1070⟩,⟨Z2141,(R (R Z7040 u18 18) u82 82),Z2141,Z2141⟩,Z3107⟩,⟨⟨(R u79 Z343 79),Z4781,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),Z6147,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2342,(R (R Z7200 u18 18) u82 82),Z2342,Z2342⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z590 u44 44),(R Z4989 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,Z6536,Z1510,Z1510⟩,⟨(R u113 Z2632 113),(R (R (R Z7276 u18 18) u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3593⟩,⟨⟨(R u79 Z751 79),(R (R Z5307 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1897,(R (R (R Z6761 u18 18) u82 82) u116 116),Z1897,Z1897⟩,⟨Z2882,(R Z7736 u44 44),Z2882,Z2882⟩,Z3883⟩⟩,⟨⟨⟨Z194,Z4648,Z194,Z194⟩,⟨Z1110,(R (R Z5859 u48 48) u112 112),Z1110,Z1110⟩,⟨Z2169,(R Z7077 u44 44),Z2169,Z2169⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z400 u88 88),Z4812,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1370,(R (R Z6199 u18 18) u82 82),Z1370,Z1370⟩,⟨(R u102 Z2382 102),(R (R Z7216 u18 18) u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨Z669,Z5081,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6580,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2732 113),Z7321,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3682⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5400,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1969 102),Z6839,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2946 113),(R Z7791 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z976,Z5493,Z976,Z976⟩,⟨Z2029,(R (R Z6901 u18 18) u82 82),Z2029,Z2029⟩,(R Z3013 u90 90)⟩,⟨⟨(R Z273 u38 38),Z4722,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5999,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2189,(R (R Z7153 u44 44) u104 104),Z2189,Z2189⟩,Z3214⟩,⟨⟨(R u26 Z471 26),Z4902,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u96 Z1427 96),(R Z6331 u44 44),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2528 113),(R (R Z7240 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3454⟩,⟨⟨Z713,(R (R Z5187 u48 48) u112 112),Z713,Z713⟩,⟨(R u102 Z1756 102),(R Z6675 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2792,(R Z7530 u88 88),Z2792,Z2792⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4298 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5649 u48 48) u112 112),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2113,(R Z6932 u88 88),Z2113,Z2113⟩,(R u127 Z3062 127)⟩,⟨⟨Z300,Z4753,Z300,Z300⟩,⟨Z1273,Z6071,Z1273,Z1273⟩,⟨Z2271,(R (R (R Z7185 u18 18) u82 82) u116 116),Z2271,Z2271⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z531 15),(R Z4944 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z6432 u44 44),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z7261 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3547⟩,⟨⟨(R u15 Z732 15),Z5219,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1825 36),(R (R Z6748 u18 18) u82 82),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2846 127),(R Z7563 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩⟩,⟨⟨⟨Z158,Z4488,Z158,Z158⟩,⟨Z1075,Z5836,Z1075,Z1075⟩,⟨Z2145,(R (R Z7044 u18 18) u82 82),Z2145,Z2145⟩,Z3116⟩,⟨⟨Z353,Z4786,Z353,Z353⟩,⟨(R u26 Z1301 26),Z6163,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2347,(R (R (R Z7204 u18 18) u82 82) u88 88),Z2347,Z2347⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1520,Z6547,Z1520,Z1520⟩,⟨(R u113 Z2636 113),(R (R (R Z7283 u18 18) u44 44) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3620⟩,⟨⟨Z758,Z5311,Z758,Z758⟩,⟨(R u102 Z1905 102),(R Z6794 u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7750 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4660 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z5869 u48 48) u112 112),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2173,(R (R Z7090 u44 44) u88 88),Z2173,Z2173⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4845 u48 48) u112 112),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1382,(R (R (R Z6207 u18 18) u82 82) u104 104),Z1382,Z1382⟩,⟨(R u102 Z2392 102),(R (R (R Z7222 u18 18) u44 44) u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3372⟩,⟨⟨Z690,Z5099,Z690,Z690⟩,⟨(R u96 Z1648 96),(R Z6591 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2743 113),Z7412,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩,⟨⟨Z940,(R (R Z5408 u48 48) u112 112),Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6849 u104 104),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7823 u44 44) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4114 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4128,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z951,Z5416,Z951,Z951⟩,⟨Z1978,(R (R Z6864 u44 44) u104 104),Z1978,Z1978⟩,⟨(R u26 Z2981 26),(R (R Z7831 u104 104) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z232 65),Z4688,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1130,Z5959,Z1130,Z1130⟩,⟨Z2178,Z7106,Z2178,Z2178⟩,Z3196⟩,⟨⟨(R u65 Z434 65),Z4886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1393 u95 95),(R (R (R Z6216 u18 18) u44 44) u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7228 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨Z696,Z5135,Z696,Z696⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6612 u44 44),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨Z2768,(R Z7502 u88 88),Z2768,Z2768⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z987,(R (R Z5505 u48 48) u112 112),Z987,Z987⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z6906 u18 18) u82 82),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u102 Z283 102),(R Z4735 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1188,(R Z6011 u44 44),Z1188,Z1188⟩,⟨Z2223,(R Z7158 u44 44),Z2223,Z2223⟩,Z3219⟩,⟨⟨Z492,(R Z4918 u76 76),Z492,Z492⟩,⟨Z1452,(R Z6364 u88 88),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R (R (R Z7245 u18 18) u82 82) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3463⟩,⟨⟨Z718,Z5192,Z718,Z718⟩,⟨Z1809,(R Z6691 u116 116),Z1809,Z1809⟩,⟨(R u102 Z2798 102),(R (R (R Z7547 u44 44) u88 88) u104 104),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4310,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1051,(R (R Z5698 u48 48) u112 112),Z1051,Z1051⟩,⟨Z2122,Z6991,Z2122,Z2122⟩,Z3093⟩,⟨⟨(R u15 Z320 15),Z4767,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1283 u90 90),(R (R Z6103 u18 18) u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R Z7191 u18 18) u82 82),Z2295,Z2295⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z557 79),(R Z4950 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1497 u95 95),Z6459,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2573 113),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3572⟩,⟨⟨(R u79 Z742 79),Z5245,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1837 36),(R (R Z6753 u18 18) u82 82),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2855,(R Z7653 u104 104),Z2855,Z2855⟩,Z3875⟩⟩,⟨⟨⟨Z179,Z4506,Z179,Z179⟩,⟨Z1084,(R (R Z5848 u48 48) u112 112),Z1084,Z1084⟩,⟨Z2156,(R (R Z7049 u18 18) u82 82),Z2156,Z2156⟩,(R Z3123 u116 116)⟩,⟨⟨Z369,Z4797,Z369,Z369⟩,⟨(R u26 Z1311 26),(R (R Z6176 u18 18) u82 82),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2367,(R (R (R Z7209 u18 18) u82 82) u88 88),Z2367,Z2367⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z647 79),(R Z5054 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,(R Z6559 u116 116),Z1535,Z1535⟩,⟨(R u36 Z2667 36),(R (R Z7288 u18 18) u82 82),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3641⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z5348 u48 48) u112 112),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1956 102),(R Z6802 u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7762 u44 44),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,Z5441,Z964,Z964⟩,⟨Z2015,(R Z6868 u104 104),Z2015,Z2015⟩,⟨Z2994,(R Z7852 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z239 65),Z4698,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5972,Z1167,Z1167⟩,⟨Z2182,Z7127,Z2182,Z2182⟩,Z3203⟩,⟨⟨(R u65 Z446 65),Z4891,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1398 26),(R (R (R Z6224 u18 18) u82 82) u116 116),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7233 u18 18) u44 44) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨Z704,Z5175,Z704,Z704⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6636 u44 44) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2778 u38 38),(R (R Z7517 u44 44) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4240 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z996 u18 18),(R (R Z5594 u48 48) u112 112),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2095,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2095,Z2095⟩,(R u127 Z3045 127)⟩,⟨⟨Z287,(R Z4744 u76 76),Z287,Z287⟩,⟨Z1195,Z6023,Z1195,Z1195⟩,⟨Z2230,(R Z7170 u116 116),Z2230,Z2230⟩,Z3223⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4924 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1470,(R (R Z6383 u44 44) u88 88),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3505⟩,⟨⟨Z722,Z5202,Z722,Z722⟩,⟨(R Z1814 u100 100),(R Z6726 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),(R (R Z7552 u44 44) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4444,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1058,Z5707,Z1058,Z1058⟩,⟨Z2134,(R Z7035 u116 116),Z2134,Z2134⟩,(R Z3097 u44 44)⟩,⟨⟨(R u79 Z335 79),Z4776,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1289 26),Z6136,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2328,(R (R (R Z7197 u18 18) u44 44) u82 82),Z2328,Z2328⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z587 u44 44),(R Z4964 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u26 Z1506 26),(R Z6523 u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7273 u18 18) u44 44) u82 82) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3579⟩,⟨⟨(R u79 Z747 79),(R (R Z5299 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1893 u38 38),(R (R Z6758 u18 18) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2875,(R (R Z7670 u104 104) u116 116),Z2875,Z2875⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4634 u48 48) u112 112),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1091,(R (R Z5853 u48 48) u112 112),Z1091,Z1091⟩,⟨Z2166,Z7057,Z2166,Z2166⟩,(R u127 Z3151 127)⟩,⟨⟨Z378,(R (R Z4809 u48 48) u112 112),Z378,Z378⟩,⟨Z1364,(R (R Z6192 u18 18) u82 82),Z1364,Z1364⟩,⟨(R u102 Z2379 102),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u79 Z658 79),Z5066,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u96 Z1542 96),Z6572,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u49 Z2719 49),(R (R Z7292 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5361,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1960 102),(R Z6824 u44 44),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),(R Z7781 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4173 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,Z5453,Z969,Z969⟩,⟨(R Z2025 u104 104),(R Z6882 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3005⟩,⟨⟨(R Z269 u38 38),(R (R Z4716 u48 48) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5988,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2186,(R Z7142 u116 116),Z2186,Z2186⟩,Z3211⟩,⟨⟨(R u65 Z452 65),(R (R Z4899 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1410 26),(R (R Z6232 u18 18) u82 82),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2525 113),(R (R Z7237 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3445⟩,⟨⟨Z709,Z5184,Z709,Z709⟩,⟨Z1712,Z6659,Z1712,Z1712⟩,⟨(R u102 Z2787 102),(R (R Z7526 u44 44) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4268,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5643 u48 48) u112 112),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2109,(R (R (R Z6914 u18 18) u82 82) u116 116),Z2109,Z2109⟩,(R u127 Z3056 127)⟩,⟨⟨(R u102 Z292 102),(R Z4750 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1235,Z6043,Z1235,Z1235⟩,⟨Z2238,(R (R Z7178 u18 18) u82 82),Z2238,Z2238⟩,Z3227⟩,⟨⟨Z512,(R Z4935 u76 76),Z512,Z512⟩,⟨Z1481,(R Z6396 u88 88),Z1481,Z1481⟩,⟨Z2541,(R (R Z7256 u18 18) u82 82),Z2541,Z2541⟩,Z3539⟩,⟨⟨(R u15 Z728 15),Z5207,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1821 36),Z6738,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2837 127),(R (R Z7559 u44 44) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3859⟩⟩,⟨⟨⟨Z141,Z4464,Z141,Z141⟩,⟨Z1071,(R (R Z5832 u48 48) u112 112),Z1071,Z1071⟩,⟨Z2142,(R (R Z7041 u18 18) u82 82),Z2142,Z2142⟩,Z3109⟩,⟨⟨(R u79 Z344 79),Z4782,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1295 26),(R Z6151 u44 44),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2343,(R (R Z7201 u18 18) u82 82),Z2343,Z2343⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u26 Z1517 26),Z6539,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2633 113),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3595⟩,⟨⟨(R u79 Z753 79),(R (R Z5308 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1899 102),(R (R Z6762 u18 18) u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2883,(R Z7738 u116 116),Z2883,Z2883⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4652,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1111,(R (R Z5863 u48 48) u112 112),Z1111,Z1111⟩,⟨Z2170,(R Z7082 u88 88),Z2170,Z2170⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z401 u104 104),(R (R Z4834 u48 48) u112 112),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1371,(R (R Z6200 u18 18) u82 82),Z1371,Z1371⟩,⟨(R u102 Z2383 102),(R (R Z7217 u18 18) u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3317⟩,⟨⟨Z671,(R (R Z5084 u48 48) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6583 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2733 113),(R (R Z7380 u104 104) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3683⟩,⟨⟨Z917,Z5401,Z917,Z917⟩,⟨(R u102 Z1970 102),(R Z6841 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),(R Z7795 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4178,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z977,(R (R Z5495 u48 48) u112 112),Z977,Z977⟩,⟨(R u36 Z2036 36),(R (R Z6902 u18 18) u82 82),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R Z3014 u90 90)⟩,⟨⟨Z275,Z4726,Z275,Z275⟩,⟨(R Z1181 u95 95),Z6000,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2214 u44 44),(R Z7154 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3215⟩,⟨⟨Z472,Z4903,Z472,Z472⟩,⟨Z1429,(R Z6332 u44 44),Z1429,Z1429⟩,⟨(R u113 Z2529 113),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3456⟩,⟨⟨Z714,(R (R Z5188 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1762 u100 100),(R Z6676 u44 44),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2793 102),(R (R Z7532 u88 88) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3771⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4299 u48 48) u112 112),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,Z5650,Z1023,Z1023⟩,⟨Z2115,(R (R Z6954 u44 44) u88 88),Z2115,Z2115⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z308 15),Z4756,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z6079,Z1274,Z1274⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7186 u18 18) u82 82),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z550 79),(R Z4945 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R Z6439 u116 116),Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3563⟩,⟨⟨(R u15 Z734 15),Z5220,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u36 Z1828 36),(R (R Z6749 u18 18) u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2847 127),Z7643,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4492,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1076,(R (R Z5839 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2146,(R (R Z7045 u18 18) u82 82),Z2146,Z2146⟩,(R Z3118 u116 116)⟩,⟨⟨Z356,Z4787,Z356,Z356⟩,⟨(R u26 Z1304 26),Z6164,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2348,(R (R (R Z7205 u18 18) u82 82) u88 88),Z2348,Z2348⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 Z1528 96),Z6548,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2645 u116 116),(R (R (R (R Z7284 u18 18) u44 44) u82 82) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3632⟩,⟨⟨(R u15 Z759 15),(R (R Z5323 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1906 102),(R Z6796 u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R Z7751 u104 104) u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,(R (R Z4036 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4668,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5870 u48 48) u112 112),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2174,(R Z7091 u88 88),Z2174,Z2174⟩,Z3175⟩,⟨⟨Z406,Z4846,Z406,Z406⟩,⟨(R Z1388 u95 95),(R (R (R Z6208 u18 18) u82 82) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2393,(R (R (R Z7224 u18 18) u82 82) u116 116),Z2393,Z2393⟩,Z3380⟩,⟨⟨Z691,Z5100,Z691,Z691⟩,⟨(R u96 (R (R Z1653 u88 88) u95 95) 96),Z6596,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R u96 (R (R Z1653 u88 88) u95 95) 96)⟩,⟨(R u113 Z2744 113),(R Z7416 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨Z941,(R (R Z5412 u48 48) u112 112),Z941,Z941⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z6851 u44 44),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2961,(R (R (R Z7824 u44 44) u104 104) u116 116),Z2961,Z2961⟩,(R Z4116 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29726 ok29726)
