import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s16235 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 134148203773960) (lf 155655) (lf 155655)) (lf 1459221260487139394) (lf 1139548161054703804) (lf 927847081589604376)) (node (node (lf 6107144219) (lf 129749620228116) (lf 6107144219) (lf 6107144219)) (lf 134705007239381) (lf 3359023) (lf 102258474123308)) (node (node (lf 12483674283) (lf 120960775323696) (lf 12483674283) (lf 12483674283)) (lf 1958119) (lf 3219847) (lf 8855419035764380090414)) (node (lf 8120705049) (lf 16846332147) (lf 7822239221555506102288) (lf 105015977410572))) (node (node (node (lf 5301739535) (lf 93463052107788) (lf 5301739535) (lf 5301739535)) (lf 128657491869899) (lf 1958111) (lf 837755296490553372)) (node (node (lf 85837127663781805736280076) (lf 990907372917112852) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 16644776150) (lf 3522881) (lf 1135007169977434156)) (node (node (lf 91277957943850287122169870) (lf 1062963873886076988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 15906726091) (lf 79167790186512) (lf 1116998268757737524)) (node (lf 1548349) (lf 138555110105330) (lf 9298113855443775946768) (lf 129755190755376))) (node (node (node (lf 13959954577) (lf 114361826246668) (lf 13959954577) (lf 13959954577)) (lf 131405532717255) (lf 3293443) (lf 954848888547082268)) (node (node (lf 1564833) (lf 972880885014036522) (lf 1564833) (lf 1564833)) (lf 8389369941) (lf 3359063) (lf 1135023662652096556)) (node (lf 62126769446929) (lf 139104396091627) (lf 9150287701274697891856) (lf 8043645207327418089526)) (node (lf 68723839311901) (lf 136905775554777) (lf 100059182366744) (lf 14495678472))) (node (node (node (lf 1237015) (lf 120960775323660) (lf 1237015) (lf 1237015)) (lf 133055269994707) (lf 3326229) (lf 8043735265026314502172)) (node (node (lf 270361) (lf 13959200816) (lf 270361) (lf 270361)) (lf 23623368796) (lf 3178861) (lf 9150404811357684154414)) (node (lf 7852236853) (lf 16040911023) (lf 6862972500923845558288) (lf 9298086860234290741312)) (node (lf 516155) (lf 16846119099) (lf 1080959575597105176) (lf 13959036936)))) (node (node (node (node (lf 1677860873) (lf 1098993765584617480) (lf 1677860873) (lf 1677860873)) (lf 56630687883271) (lf 1056891) (lf 1116998268757737496)) (node (node (lf 14698373275) (lf 891816085010481172) (lf 14698373275) (lf 14698373275)) (lf 134155184308437) (lf 3277107) (lf 117653515960364)) (node (node (lf 33538393350187) (lf 1099008059235991600) (lf 33538393350187) (lf 33538393350187)) (lf 16577781959) (lf 3383707) (lf 954863182198259764)) (node (lf 94905178124558541550665770) (lf 16846315731) (lf 7822257235954015617040) (lf 134153237331988))) (node (node (node (lf 13892968591) (lf 1062942977795899404) (lf 13892968591) (lf 13892968591)) (lf 129757137731786) (lf 8658067569) (lf 1116978477548273692)) (node (node (lf 990895282853224602) (lf 13959036966) (lf 990895282853224602) (lf 990895282853224602)) (lf 121510733439179) (lf 3260741) (lf 1116994970222805036)) (node (node (lf 130854635823274) (lf 120960775323716) (lf 130854635823274) (lf 130854635823274)) (lf 16846250187) (lf 837748699420622864) (lf 1135020364117164084)) (node (lf 68723839311931) (lf 7986667575) (lf 9298275985030361579536) (lf 1342275592))) (node (node (node (lf 15944596496403) (lf 115454224400396) (lf 15944596496403) (lf 15944596496403)) (lf 16174948559) (lf 3178765) (lf 1134992876326256668)) (node (node (lf 1564827) (lf 114361155076144) (lf 1564827) (lf 1564827)) (lf 139103053766869) (lf 3359067) (lf 1117024657037197356)) (node (lf 92487031301390908245950482) (lf 138554573168874) (lf 819734300642869264) (lf 8043735279319965663286)) (node (lf 68723570745373) (lf 2056315) (lf 116553870049304) (lf 4563714056))) (node (node (node (lf 5838675991) (lf 93461709930516) (lf 5838675991) (lf 5838675991)) (lf 64327135158341) (lf 3473693) (lf 9298140883638609985564)) (node (node (lf 10805813393) (lf 129749620391984) (lf 10805813393) (lf 10805813393)) (lf 23623368736) (lf 3375473) (lf 9150422825756193669166)) (node (lf 135252682399922) (lf 1657395039200723052) (lf 9150368766067990708240) (lf 8855401031261475225664)) (node (lf 1564859) (lf 114852675792889672121417788) (lf 102258474123288) (lf 97861098684424)))) (node (node (node (node (lf 5033517067) (lf 4563566604) (lf 5033517067) (lf 5033517067)) (lf 15436792007) (lf 1007727) (lf 1080980466318344216)) (node (node (lf 18143888187405) (lf 120952453627924) (lf 18143888187405) (lf 18143888187405)) (lf 119311441748167) (lf 3391803) (lf 138546787024940)) (node (node (lf 59927477723179) (lf 114361826312252) (lf 59927477723179) (lf 59927477723179)) (lf 2040049) (lf 3490021411) (lf 954865381221548084)) (node (lf 103916399648939) (lf 2007157) (lf 7822284257551779889168) (lf 105014769352746))) (node (node (node (lf 10035172900632860393480) (lf 108856349163532) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 1695823) (lf 1056889) (lf 7084333436405832597532)) (node (node (lf 270351) (lf 93463052156970) (lf 270351) (lf 270351)) (lf 9224371956933029609626) (lf 3457353) (lf 963875879145439276)) (node (node (lf 26941189365777) (lf 1098992671576195142) (lf 26941189365777) (lf 26941189365777)) (lf 1941613) (lf 1116971880478343184) (lf 1117009263874179124)) (node (lf 33539064438813) (lf 16712130743) (lf 819740897712504856) (lf 13958742024))) (node (node (node (lf 46731190542357) (lf 114362497417228) (lf 46731190542357) (lf 46731190542357)) (lf 1728595) (lf 3375377) (lf 7822257242551085383708)) (node (node (lf 1826959) (lf 1098976173398310960) (lf 1826959) (lf 1826959)) (lf 16980353237) (lf 3408225) (lf 927837185984856110)) (node (lf 133053390700723) (lf 7449731119) (lf 954842291477250064) (lf 7822284280641524072506)) (node (lf 139101174472861) (lf 16980599027) (lf 138546786959384) (lf 846770192460890120))) (node (node (node (lf 1677910025) (lf 97859890708500) (lf 1677910025) (lf 1677910025)) (lf 51132995510293) (lf 3408159) (lf 864786790262095916)) (node (node (lf 352291) (lf 1062958370958917680) (lf 352291) (lf 352291)) (lf 1925351) (lf 3539313) (lf 8043645202929371578414)) (node (lf 3691421721) (lf 1657395039200706608) (lf 927820693310439440) (lf 8855401042256591503444)) (node (lf 4362575921) (lf 139105067180253) (lf 131948911951896) (lf 114361826246664)))) (node (node (node (node (lf 1206988891270258698) (lf 14495678476) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 12175328513094792527882) (lf 2056431) (lf 1135039055815114776)) (node (node (lf 51131384569869) (lf 1062958370958917652) (lf 51131384569869) (lf 51131384569869)) (lf 9076798002144061472918) (lf 3350935) (lf 963870381587218476)) (node (node (lf 59926672416781) (lf 972886383780216892) (lf 59926672416781) (lf 59926672416781)) (lf 7315742763) (lf 105557411659811) (lf 927847081589604404)) (node (lf 9224227824150620029098) (lf 139104933028083) (lf 9150449830861283524624) (lf 105015977410608))) (node (node (node (lf 10035244966473436856328) (lf 118759201587212) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 114912858300615) (lf 3162371) (lf 9150368772665060474908)) (node (node (lf 10551816850932691550222) (lf 9002812842170206535722) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 8389369947) (lf 3457359) (lf 1135012667535654956)) (node (lf 62125695688721) (lf 68727060930605) (lf 702640710196887568) (lf 1135039055815114804)) (node (lf 35738221977629) (lf 16577650871) (lf 1116978477548142616) (lf 103358119706632))) (node (node (node (lf 10182981046451145187346) (lf 120960238452748) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 133605092925651) (lf 3522833) (lf 8855301932278463594524)) (node (node (lf 4362346525) (lf 118759872757808) (lf 4362346525) (lf 4362346525)) (lf 1135028616763703452) (lf 3514795) (lf 1116988373152989230)) (node (lf 3557187605) (lf 16175194287) (lf 1116971880478507024) (lf 8855419042361449857082)) (node (lf 1135012671898730652) (lf 16846315739) (lf 864786790262095896) (lf 97859890708488))) (node (node (node (lf 1269787) (lf 13959036948) (lf 1269787) (lf 1269787)) (lf 12544308438262509764628) (lf 3162407) (lf 1080959575597105196)) (node (node (lf 32438747504683) (lf 134154378182704) (lf 32438747504683) (lf 32438747504683)) (lf 7852630117) (lf 3252619) (lf 9150512897748741242926)) (node (lf 8120623129) (lf 132507124990160) (lf 1080943082922737680) (lf 12818186248)) (node (lf 12953567392) (lf 139104664527037) (lf 954863182198259736) (lf 108856349327368))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14497218568) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1630279) (lf 1139548161054572732) (lf 954868679756480536)) (node (node (lf 6107389979) (lf 134148203610132) (lf 6107389979) (lf 6107389979)) (lf 120960776315090) (lf 3457327) (lf 105557411659820)) (node (node (lf 128655344124075) (lf 129756868476976) (lf 128655344124075) (lf 128655344124075)) (lf 2023655) (lf 3375485) (lf 9150666020136072118318)) (node (lf 1405189058061565976) (lf 16443662547) (lf 8855256889685120040976) (lf 12818350092))) (node (node (node (lf 5301985295) (lf 891806189405683724) (lf 5301985295) (lf 5301985295)) (lf 14832771275) (lf 1958079) (lf 864776894657429532)) (node (node (lf 85837127663781805736230924) (lf 120960775323668) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16644776148) (lf 3547567) (lf 864793387331960876)) (node (node (lf 91277957943850287122137102) (lf 990910677894529084) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15906726059) (lf 783705503086870544) (lf 1135012667535654964)) (node (lf 35738222026805) (lf 136355885498580) (lf 8855419019271705673744) (lf 134153237332016))) (node (node (node (lf 1812111379) (lf 118759872757772) (lf 1812111379) (lf 1812111379)) (lf 8781650092566125297806) (lf 3178761) (lf 981870486713958428)) (node (node (lf 1826977) (lf 8707709972986590625834) (lf 1826977) (lf 1826977)) (lf 6241820701) (lf 3408215) (lf 1080981565829988396)) (node (lf 11215908654132681342992) (lf 16175177963) (lf 9297861653864642740240) (lf 8855301946572114755638)) (node (lf 33538661785629) (lf 16712130777) (lf 102258474057752) (lf 120952453234696))) (node (node (node (lf 1677910035) (lf 129756868476940) (lf 1677910035) (lf 1677910035)) (lf 133055538430163) (lf 3424537) (lf 8855392004271011168284)) (node (node (lf 4362346513) (lf 115454224400432) (lf 4362346513) (lf 4362346513)) (lf 23623073824) (lf 3244397) (lf 7084387489496965791790)) (node (lf 7852171285) (lf 16040714415) (lf 7084333429808762830864) (lf 7896161332227578953792)) (node (lf 516151) (lf 2072701) (lf 1116988373152940056) (lf 14495907848)))) (node (node (node (node (lf 1188963496839159814) (lf 129756868476936) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 126458200178887) (lf 1056887) (lf 1135012667535654936)) (node (node (lf 1286173) (lf 114361826246676) (lf 1286173) (lf 1286173)) (lf 1540278906820018198) (lf 3326259) (lf 119852807651372)) (node (node (lf 26941055131661) (lf 9002857882564526833714) (lf 26941055131661) (lf 26941055131661)) (lf 16712081639) (lf 3408255) (lf 1080963973643681844)) (node (lf 94905178124558541550665754) (lf 16846315699) (lf 8855274904083629555728) (lf 12818186278))) (node (node (node (lf 1187857) (lf 97859890708492) (lf 1187857) (lf 1187857)) (lf 15839396042) (lf 1056893) (lf 1134992876326191132)) (node (node (lf 120958896808090) (lf 1098976173398310950) (lf 120958896808090) (lf 120958896808090)) (lf 9224371956933029675210) (lf 3293509) (lf 1135009369000722476)) (node (node (lf 1071961176664260750) (lf 129756868476996) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16846250155) (lf 864770297587499024) (lf 963886874261880884)) (node (lf 33539064504365) (lf 16712130803) (lf 85764859985944) (lf 93461307031560))) (node (node (node (lf 46730922074131) (lf 14496071692) (lf 46730922074131) (lf 46730922074131)) (lf 14027448465) (lf 3195149) (lf 7084369465202851627036)) (node (node (lf 1237135) (lf 945853783786012720) (lf 1237135) (lf 1237135)) (lf 16980353243) (lf 3391835) (lf 1135039055815114796)) (node (lf 92487031319405306755432466) (lf 1957999) (lf 837748699420786704) (lf 8855392018564662329398)) (node (lf 106115557187741) (lf 8389615707) (lf 119852807585816) (lf 14495825928))) (node (node (node (lf 5838921751) (lf 846770192460890132) (lf 5838921751) (lf 5838921751)) (lf 46734814781461) (lf 3490077) (lf 95661001654316)) (node (node (lf 12953329821) (lf 134148203774000) (lf 12953329821) (lf 12953329821)) (lf 876647) (lf 3457393) (lf 7600923345159537033262)) (node (lf 1107989974220161174) (lf 1657386792662171696) (lf 819734300642934800) (lf 8855419045659984740416)) (node (lf 1564855) (lf 139105067245805) (lf 105557411659800) (lf 118759201587208)))) (node (node (node (node (lf 15944059559947) (lf 108856348934156) (lf 15944059559947) (lf 15944059559947)) (lf 4765294601) (lf 974959) (lf 1117009263874179096)) (node (node (lf 33537050976269) (lf 129749620391956) (lf 33537050976269) (lf 33537050976269)) (lf 135804250415303) (lf 3440955) (lf 864791188308672556)) (node (node (lf 59926403964941) (lf 118759872823356) (lf 59926403964941) (lf 59926403964941)) (lf 16644964582) (lf 4496719916) (lf 1080966172666970164)) (node (lf 138001394393267) (lf 68727329169461) (lf 7896071233846752313360) (lf 860290894329774122))) (node (node (node (lf 10035244958226898321416) (lf 14495907852) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1504262753983479878) (lf 1056881) (lf 7822203199355556839452)) (node (node (lf 221207) (lf 891806189405732906) (lf 221207) (lf 221207)) (lf 9224371956382669815962) (lf 3162443) (lf 981890277923356716)) (node (node (lf 62125695688749) (lf 1062968272603676742) (lf 62125695688749) (lf 62125695688749)) (lf 68727060930667) (lf 1134986279256260624) (lf 1117010363385823284)) (node (lf 68723570860077) (lf 16577880279) (lf 864776894657298456) (lf 14495612936))) (node (node (node (lf 46732801155093) (lf 118760543928332) (lf 46732801155093) (lf 46732801155093)) (lf 50033618231379) (lf 3440913) (lf 8855274910680699322396)) (node (node (lf 1318945) (lf 103358656905264) (lf 1318945) (lf 1318945)) (lf 14832803997) (lf 3440993) (lf 954858784151732270)) (node (lf 16241836211) (lf 16175194347) (lf 963849490866208784) (lf 8855301948771138011194)) (node (lf 105565801365660) (lf 16980599019) (lf 95661001654296) (lf 93463052107784))) (node (node (node (lf 2214797333) (lf 103358119936020) (lf 2214797333) (lf 2214797333)) (lf 64327672045589) (lf 3473695) (lf 927837185984806956)) (node (node (lf 417827) (lf 1098987168514752560) (lf 417827) (lf 417827)) (lf 1990887) (lf 3178869) (lf 8855301942174068244526)) (node (lf 8120623157) (lf 16175194349) (lf 954842291477315600) (lf 9298140914424935563348)) (node (lf 96718788228421268288176160) (lf 139105067180221) (lf 136347495333912) (lf 118759872757768)))) (node (node (node (node (lf 1140973579) (lf 134148203380748) (lf 1140973579) (lf 1140973579)) (lf 14698537163) (lf 2023663) (lf 783712100156801052)) (node (node (lf 85835946946058649289785356) (lf 1098987168514752532) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9076798001593970114710) (lf 3375425) (lf 981884780365135916)) (node (node (lf 59927477723149) (lf 8707755018878469062716) (lf 59927477723149) (lf 59927477723149)) (lf 7181262891) (lf 105557613084724) (lf 954868679756480564)) (node (lf 9224227824150620029082) (lf 139104664576213) (lf 9298023783451228373008) (lf 12818350128))) (node (node (node (lf 10738606222) (lf 1098976173398310924) (lf 10738606222) (lf 10738606222)) (lf 131405666967755) (lf 3227907) (lf 819740897712701468)) (node (node (lf 1319067) (lf 846770192997908522) (lf 1319067) (lf 1319067)) (lf 6241869853) (lf 3490127) (lf 1080977167783411756)) (node (lf 35737416605713) (lf 13429788193594314408036) (lf 7084252365015470014480) (lf 1135043453861691444)) (node (lf 68723839311925) (lf 2039929) (lf 1134992876326060056) (lf 4563566600))) (node (node (node (lf 10182981059645284720658) (lf 134154378182668) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133605361361107) (lf 3178773) (lf 9150449837458353291292)) (node (node (lf 270365) (lf 990895278289027120) (lf 270365) (lf 270365)) (lf 1827035) (lf 3539297) (lf 1135002771930906670)) (node (lf 7852171315) (lf 16040943823) (lf 1134986279256424464) (lf 7822347334334842257472)) (node (lf 138551150198940) (lf 16846315707) (lf 927837185984806936) (lf 103358119936008))) (node (node (node (lf 1946378259) (lf 115454224236564) (lf 1946378259) (lf 1946378259)) (lf 121510599237843) (lf 3309863) (lf 1116988373152940076)) (node (node (lf 90068884478223274941366282) (lf 118761349333040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7315693637) (lf 3424633) (lf 8855392014166615818286)) (node (lf 4362510361) (lf 7852679251) (lf 1116971880478572560) (lf 12818104332)) (node (lf 565315) (lf 139104664395965) (lf 1080963973643681816) (lf 115454224400392))))) (node (node (node (node (node (lf 2617319431) (lf 134154378182664) (lf 2617319431) (lf 2617319431)) (lf 5839118407) (lf 1139548160517701820) (lf 981890277923356696)) (node (node (lf 12550643867) (lf 1098976173398310932) (lf 12550643867) (lf 12550643867)) (lf 134154915848402) (lf 3211569) (lf 113254932578348)) (node (node (lf 15704899755) (lf 134154915053616) (lf 15704899755) (lf 15704899755)) (lf 1892551) (lf 3391869) (lf 9298276001523035996206)) (node (lf 1531963) (lf 16443662515) (lf 9150404794865009737744) (lf 12818104340))) (node (node (node (lf 11745239183) (lf 114360618139660) (lf 11745239183) (lf 11745239183)) (lf 15906513099) (lf 1126035162746568894) (lf 954848888547016732)) (node (node (lf 103364831715482) (lf 134154915053588) (lf 103364831715482) (lf 103364831715482)) (lf 12765696388745191374874) (lf 3178821) (lf 954865381221548076)) (node (node (lf 131403384971407) (lf 14497218628) (lf 131403384971407) (lf 131403384971407)) (lf 16040943819) (lf 79168327057424) (lf 954876376337989684)) (node (lf 35738222026797) (lf 138554908754132) (lf 9150566924451595370512) (lf 105015977476156))) (node (node (node (lf 3422724115) (lf 1062952873400696844) (lf 3422724115) (lf 3422724115)) (lf 8781650092566125265038) (lf 3227913) (lf 1080949679992504348)) (node (node (lf 1269911) (lf 97861098684464) (lf 1269911) (lf 1269911)) (lf 8389369885) (lf 3424599) (lf 1117010363385823276)) (node (lf 1466419) (lf 16980484331) (lf 783705503087034384) (lf 9150449851752004452406)) (node (lf 68723570810925) (lf 16712114393) (lf 105557411594264) (lf 129749619998728))) (node (node (node (lf 1677910023) (lf 103358119854100) (lf 1677910023) (lf 1677910023)) (lf 133055538446547) (lf 3375389) (lf 9298113862040845713436)) (node (node (lf 270353) (lf 14496071728) (lf 270353) (lf 270353)) (lf 193522637176864) (lf 3342701) (lf 7822257252446690033710)) (node (lf 3691405351) (lf 8855513644349823500462) (lf 7822203192758487072784) (lf 8855392024062220468288)) (node (lf 516143) (lf 114852675792889672658419772) (lf 1135002771930857496) (lf 129749620228104)))) (node (node (node (node (lf 2885787659) (lf 1099008059235991560) (lf 2885787659) (lf 2885787659)) (lf 14362984647) (lf 1056879) (lf 954876376337989656)) (node (node (lf 15944730714125) (lf 118759872757780) (lf 15944730714125) (lf 15944730714125)) (lf 1540295949585891350) (lf 3178809) (lf 131948911951916)) (node (node (lf 59926672416811) (lf 9002920932959310135346) (lf 59926672416811) (lf 59926672416811)) (lf 1974503) (lf 79167790276624) (lf 1116992771199516724)) (node (lf 94905178124558541550600218) (lf 16309182643) (lf 9150422809263519252496) (lf 105015306240038))) (node (node (node (lf 26939175854093) (lf 103358119936012) (lf 26939175854093) (lf 26939175854093)) (lf 15839494346) (lf 8658067521) (lf 783712100559470620)) (node (node (lf 120958896832669) (lf 801734195516145706) (lf 120958896832669) (lf 120958896832669)) (lf 8191345281055680184474) (lf 3342661) (lf 927847081589604396)) (node (node (lf 130854635823246) (lf 134154915053636) (lf 130854635823246) (lf 130854635823246)) (lf 15772246187) (lf 954842291477086224) (lf 981901273039798324)) (node (lf 33539064504349) (lf 16712130791) (lf 783712100156669976) (lf 3221323784))) (node (node (node (lf 29139004465171) (lf 129749620391948) (lf 29139004465171) (lf 29139004465171)) (lf 16174948497) (lf 3244301) (lf 7822239228152575868956)) (node (node (lf 1826967) (lf 118759201587248) (lf 1826967) (lf 1826967)) (lf 14832853149) (lf 3318163) (lf 819750793317351470)) (node (lf 133603213631667) (lf 7584211023) (lf 864770297587662864) (lf 9298113876334496874550)) (node (lf 139101174472891) (lf 8389615675) (lf 131948911886360) (lf 129749620146184))) (node (node (node (lf 14429905047) (lf 118758664650772) (lf 14429905047) (lf 14429905047)) (lf 64327135158293) (lf 3522845) (lf 819750793317302316)) (node (node (lf 12953329809) (lf 114362497417264) (lf 12953329809) (lf 12953329809)) (lf 942183) (lf 3482023) (lf 7822284274044454305838)) (node (lf 135252682399894) (lf 13577380161132323242032) (lf 837748699420852240) (lf 9150666030031676768320)) (node (lf 1564847) (lf 139105067245789) (lf 113254932578328) (lf 1062947375842476040)))) (node (node (node (node (lf 24740957921293) (lf 13958807564) (lf 24740957921293) (lf 24740957921293)) (lf 22012264456) (lf 14093889000144529899582) (lf 1135023662652096536)) (node (node (lf 51129237020685) (lf 134148203773972) (lf 51129237020685) (lf 51129237020685)) (lf 119311441649815) (lf 3506491) (lf 927841584031383596)) (node (node (lf 33538393350157) (lf 1062952873400762428) (lf 33538393350157) (lf 33538393350157)) (lf 1925227) (lf 105557411594275) (lf 1116994970222805044)) (node (lf 103916399583387) (lf 112434528969722038816768052) (lf 8043645186436697161744) (lf 105014769516586))) (node (node (node (lf 10035244966473436872716) (lf 120952453464076) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 1504262753983479822) (lf 8657969217) (lf 7895990175650529263644)) (node (node (lf 221199) (lf 990885382684278826) (lf 221199) (lf 221199)) (lf 1810525) (lf 3244363) (lf 1080969471201902636)) (node (node (lf 35737416622097) (lf 1098997070428012626) (lf 35737416622097) (lf 35737416622097)) (lf 68727060930661) (lf 702640709660016656) (lf 1117012562409111604)) (node (lf 68723570860061) (lf 16577880247) (lf 954848888546885656) (lf 129749619933192))) (node (node (node (lf 46732801187861) (lf 1062958370958917644) (lf 46732801187861) (lf 46732801187861)) (lf 102158438002440724053245970) (lf 3457297) (lf 7600923335263932383260)) (node (node (lf 2214830105) (lf 891816085010481200) (lf 2214830105) (lf 2214830105)) (lf 139103053717661) (lf 3473761) (lf 981880382318608430)) (node (lf 16241868979) (lf 16175194343) (lf 981863889644126224) (lf 9298023806540972556346)) (node (lf 138551351550138) (lf 16980599003) (lf 819750793317302296) (lf 118758664650760))) (node (node (node (lf 1677893641) (lf 4563795988) (lf 1677893641) (lf 1677893641)) (lf 64327135043605) (lf 3490079) (lf 954858784151683116)) (node (node (lf 10847144912192639614982) (lf 115462680231984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1990891) (lf 3277173) (lf 9150449847353957941294)) (node (lf 4362526745) (lf 16175194321) (lf 963849490866274320) (lf 9298239993616737894484)) (node (lf 12953567420) (lf 139105067049149) (lf 138546787024920) (lf 1062952873400696840)))) (node (node (node (node (lf 1140973575) (lf 93461709930508) (lf 1140973575) (lf 1140973575)) (lf 15772278987) (lf 2023647) (lf 85765396987932)) (node (node (lf 85837127537679366701088780) (lf 120960238452756) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136903762043093) (lf 3473729) (lf 1080963973643681836)) (node (node (lf 1433647) (lf 118761215983676) (lf 1433647) (lf 1433647)) (lf 16040960235) (lf 116553870237748) (lf 981890277923356724)) (node (lf 9224227824150619963546) (lf 139104933028053) (lf 8855391997673941401616) (lf 14966980656))) (node (node (node (lf 13959831694) (lf 103358656905228) (lf 13959831694) (lf 13959831694)) (lf 131405666967751) (lf 3260675) (lf 837755296490618908)) (node (node (lf 1319063) (lf 7305757423382114566186) (lf 1319063) (lf 1319063)) (lf 51133398294557) (lf 3162451) (lf 1117005965339246636)) (node (lf 62126769446957) (lf 13429734148749317144620) (lf 7822122127965194256400) (lf 7822257256844736544822)) (node (lf 35738221912093) (lf 1693423836756623476) (lf 95660598984728) (lf 13958807560))) (node (node (node (lf 10182981059645553156114) (lf 118761349333004) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1089990970954121427) (lf 3277077) (lf 9298023790048298139676)) (node (node (lf 2214797329) (lf 1062952873400696880) (lf 2214797329) (lf 2214797329)) (lf 1827031) (lf 3162467) (lf 7084369475098456277038)) (node (lf 64324987412501) (lf 16040943791) (lf 783705503489703952) (lf 8855365002464456196160)) (node (lf 138551351550108) (lf 16846250203) (lf 954858784151683096) (lf 4563795976))) (node (node (node (lf 1946378251) (lf 14495907860) (lf 1946378251) (lf 1946378251)) (lf 134704738771155) (lf 3162411) (lf 1135002771930857516)) (node (node (lf 90068884532266470469812234) (lf 1062964968028782640) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 7852564549) (lf 3449251) (lf 9298113871936450363438)) (node (lf 8120705077) (lf 7852679219) (lf 1134986279256490000) (lf 105014769303564)) (node (lf 614467) (lf 139104127525053) (lf 1116992771199516696) (lf 14496071688))))) (node (node (node (node (node (lf 1677795335) (lf 118761349333000) (lf 1677795335) (lf 1677795335)) (lf 5302181895) (lf 1139544861982818492) (lf 1080969471201902616)) (node (node (lf 14698127515) (lf 103358656905236) (lf 14698127515) (lf 14698127515)) (lf 134155184283858) (lf 3162419) (lf 116553870114860)) (node (node (lf 15704998059) (lf 1098999263142838320) (lf 15704998059) (lf 15704998059)) (lf 16040911047) (lf 3416479) (lf 864791188308672564)) (node (lf 94902964506261946789871642) (lf 16577880243) (lf 7084387473004291375120) (lf 12818186260))) (node (node (node (lf 13892722831) (lf 118758664650764) (lf 13892722831) (lf 13892722831)) (lf 15906611409) (lf 8658067577) (lf 1080949679992438812)) (node (node (lf 120957017759898) (lf 4563796006) (lf 120957017759898) (lf 120957017759898)) (lf 12765696388745191309338) (lf 3227973) (lf 1080966172666970156)) (node (node (lf 104465350082702) (lf 118761349333060) (lf 104465350082702) (lf 104465350082702)) (lf 16040943787) (lf 819734300642705424) (lf 1117005965339246644)) (node (lf 35738222026781) (lf 8121147447) (lf 9150666003643397701648) (lf 129755190755396))) (node (node (node (lf 5570207763) (lf 13959200780) (lf 5570207763) (lf 5570207763)) (lf 8781650092016033906830) (lf 3326217) (lf 1116978477548339228)) (node (node (lf 1269903) (lf 891810587452260400) (lf 1269903) (lf 1269903)) (lf 14832853205) (lf 3473751) (lf 1080983764853276716)) (node (lf 32439284441139) (lf 16980517101) (lf 79168327221264) (lf 7896161326730020814902)) (node (lf 68723570810909) (lf 136905708437720) (lf 113254932512792) (lf 134148203380744))) (node (node (node (lf 3691192343) (lf 134148203528212) (lf 3691192343) (lf 3691192343)) (lf 1744981) (lf 3391773) (lf 8855419025868775440412)) (node (node (lf 532513) (lf 120952453627952) (lf 532513) (lf 532513)) (lf 193522637176864) (lf 3285391) (lf 8855274920576303972398)) (node (lf 104465887019158) (lf 1974385) (lf 8855220860888101011472) (lf 9150539929242110165056)) (node (lf 1581247) (lf 114852675792889672658288700) (lf 100059182432280) (lf 134148203610120)))) (node (node (node (node (lf 5033271307) (lf 3221389324) (lf 5033271307) (lf 5033271307)) (lf 15436726471) (lf 1007735) (lf 981901273039798296)) (node (node (lf 33537051025421) (lf 14496071700) (lf 33537051025421) (lf 33537051025421)) (lf 1540295949585793046) (lf 3359035) (lf 136347495333932)) (node (node (lf 33538124898317) (lf 1098997068280528946) (lf 33538124898317) (lf 33538124898317)) (lf 2040039) (lf 79169333854224) (lf 864793387331960884)) (node (lf 94905178124557991190806554) (lf 9224480056519836713138) (lf 7600923328666862616592) (lf 134153237332006))) (node (node (node (lf 26939175837705) (lf 4563795980) (lf 26939175837705) (lf 26939175837705)) (lf 15839494352) (lf 8658034801) (lf 6715398554930970476572)) (node (node (lf 270363) (lf 846770192460939306) (lf 270363) (lf 270363)) (lf 9224371956933029675162) (lf 3424585) (lf 954868679756480556)) (node (node (lf 35737416622125) (lf 118761216065606) (lf 35737416622125) (lf 35737416622125)) (lf 9224444023324234301610) (lf 1080943082922508304) (lf 1080980466318344244)) (node (lf 68723570860085) (lf 16712130775) (lf 85765396856856) (lf 103358119641096))) (node (node (node (lf 29139004497941) (lf 134148203773964) (lf 29139004497941) (lf 29139004497941)) (lf 131955422773392) (lf 3326221) (lf 7084387479601361141788)) (node (node (lf 1564815) (lf 1062947375842476080) (lf 1564815) (lf 1564815)) (lf 139103053766813) (lf 3375457) (lf 864786790262145070)) (node (lf 12483739827) (lf 7584210991) (lf 927820693310373904) (lf 9150666024534118629430)) (node (lf 139100906021021) (lf 8255135803) (lf 136347495268376) (lf 93461709930504))) (node (node (node (lf 1677910037) (lf 1098971775351734292) (lf 1677910037) (lf 1677910037)) (lf 64327672045637) (lf 3359007) (lf 837765192095219756)) (node (node (lf 319523) (lf 118760543928368) (lf 319523) (lf 319523)) (lf 106994141370981130044981282) (lf 3506545) (lf 7896071250339426730030)) (node (lf 4362526773) (lf 1657395039200722992) (lf 864770297587728400) (lf 9298239982621621616704)) (node (lf 1581121) (lf 139105067245757) (lf 116553870114840) (lf 1098976173398310920)))) (node (node (node (node (lf 1206988890464952330) (lf 115454224007180) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 1663051) (lf 2056439) (lf 1117024657037197336)) (node (node (lf 51131384569877) (lf 990900775847247892) (lf 51131384569877) (lf 51131384569877)) (lf 9076798002144061571270) (lf 3522875) (lf 954863182198259756)) (node (node (lf 59927477755949) (lf 936857586761252924) (lf 59927477755949) (lf 59927477755949)) (lf 7315742795) (lf 105557613084716) (lf 1135009369000722484)) (node (lf 138001394393259) (lf 112434676543674628493180980) (lf 8855301925681393827856) (lf 105015306240048))) (node (node (node (lf 10035244966473436872712) (lf 129749620228108) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 1504262753983447054) (lf 1056833) (lf 8855220867485170778140)) (node (node (lf 188431) (lf 1062942977795948586) (lf 188431) (lf 188431)) (lf 6241869909) (lf 3359055) (lf 1116998268757737516)) (node (node (lf 62126769446959) (lf 1098999269853921372) (lf 62126769446959) (lf 62126769446959)) (lf 62129722662957) (lf 6420169578360718196752) (lf 1117024657037197364)) (node (lf 35738221977645) (lf 16577781943) (lf 1080949679992307736) (lf 3221389320))) (node (node (node (lf 10182836931263069331474) (lf 115462680231948) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 120410953392339) (lf 3490065) (lf 7822284264148849655836)) (node (node (lf 2214830097) (lf 114361826246704) (lf 2214830097) (lf 2214830097)) (lf 16980353181) (lf 3490145) (lf 1080959575597154350)) (node (lf 133053390700723) (lf 16175194319) (lf 1080943082922672144) (lf 8855392020763685584954)) (node (lf 1135012671898730652) (lf 16980598971) (lf 837765192095219736) (lf 1062942977795899400))) (node (node (node (lf 10330320810210796666888) (lf 108856349163540) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12544308438262509879316) (lf 3522847) (lf 981880382318559276)) (node (node (lf 1400875) (lf 14497218608) (lf 1400875) (lf 1400875)) (lf 16242262246) (lf 3309941) (lf 9298023799943902789678)) (node (lf 8120705079) (lf 16175177937) (lf 981863889644191760) (lf 12818104328)) (node (lf 106115624304800) (lf 139104664527069) (lf 864791188308672536) (lf 1098981670956531720)))) (node (node (node (node (lf 3154255887) (lf 846770192460890124) (lf 3154255887) (lf 3154255887)) (lf 15772377291) (lf 2023615) (lf 819740897712635932)) (node (node (lf 85837127663781805736280084) (lf 118761349333012) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 14564376788) (lf 3506497) (lf 1116992771199516716)) (node (node (lf 26941189349415) (lf 990906279848017980) (lf 26941189349415) (lf 26941189349415)) (lf 16846266603) (lf 702640708586242064) (lf 1080969471201902644)) (node (lf 9224227823600260169882) (lf 1135043461982863572) (lf 9150539902853831098384) (lf 115461539381296))) (node (node (node (lf 114359947894926) (lf 891816085010481164) (lf 114359947894926) (lf 114359947894926)) (lf 114912858267791) (lf 3285391) (lf 864776894657495068)) (node (node (lf 1319055) (lf 936852087995072554) (lf 1319055) (lf 1319055)) (lf 68725718605853) (lf 3424597) (lf 1080980466318344236)) (node (lf 62125695672337) (lf 13429788191944845590572) (lf 8855139796094808195088) (lf 7822284278442500816950)) (node (lf 68723839311917) (lf 16712130805) (lf 3490021400) (lf 115454224007176))) (node (node (node (lf 10182981059645553180693) (lf 1098993765584617484) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 119861130461395) (lf 3293461) (lf 7822347314543632957468)) (node (node (lf 4362346521) (lf 1098981670956531760) (lf 4362346521) (lf 4362346521)) (lf 1827023) (lf 3342691) (lf 8855256906177794457646)) (node (lf 4094074901) (lf 16040911055) (lf 6715398548333900709904) (lf 9150512907644345892928)) (node (lf 532543) (lf 16846250171) (lf 981880382318559256) (lf 111055640854536))) (node (node (node (lf 3959660571) (lf 120952453464084) (lf 3959660571) (lf 3959660571)) (lf 134705007206611) (lf 3309867) (lf 100059182432300)) (node (node (lf 129205167055019) (lf 1098993765584617520) (lf 129205167055019) (lf 129205167055019)) (lf 6912794663) (lf 3187075) (lf 9150548926545760272430)) (node (lf 8120606745) (lf 16577896691) (lf 7084369458605781860368) (lf 12818186252)) (node (lf 680003) (lf 1139548161054703836) (lf 954865381221548056) (lf 129749620391944))))))
set_option maxRecDepth 524288 in
private def p16235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xba24fdc023046d27de16289ce93eb1cec32381dd0d1e17cc4fb89f493f30f8415949f7858a10ac00a80db03420b9c26884d512de115405080b5001200c24fac57b01db03b40fc407b80f6027a4e7c0db027e00544e089cf09aa02d422a8034875308141d4806b051d27ce0a089a493af0d344eb42b181120ac2041c083079e0632234c0a108d200d24f8c2b505860ffc1cd873093df0ee421249ed810e0ac24eec081057e0f2c15349db84360ac24e7c0db13b513a64ee8234899b0f34266834f01f213a4240848f139e04824f5c0dd0be527a610d837181120f84158436b86e210341b549e781b60b9a4f2c0d913c710d42fe49e1804a04aa4efc4370bf9277610b822c93b727044ecc9710141275e010823493ab01fc05049d3869a081411b44f1894213c24e8c9cb05d1273e05a818c939b0b9c4e5c4d709dd116622c803693930d6409549c786c604aa4e2c03908d3115423449c385ca26761f4898189ba13424bec9c112e724fc01b494b803e00da49ec441099d20a607581f88a1700d41b6845988b213c2284c42b058a0b92283c26910e914163d687e502261f3a280c4df06d913fe1ac8128892f125c26d44fd871a055227cc3e705f20fa227ac1ed133913b606d897289d7227c49644e7822a20a226cc43105c91336214897c897703ac4c041fb83f62632243c31b090d128e060894a8243079409040fb81e203ea07ac0e3127903be07780f482470794091421983fa08620c4c1e10311052e079814a840307ec100425583fe0952237c4a308dd128625184a0892f128c24b44598946116205cc4d9017111ae26c846a8933136425d445789b2115a227c499089d111e24c8446891712642454003899a000a26fc4ed09d512e627684b8896313b4258448389da120a25fc4fd097d131627e84c4895f13f425744dd8a0e1412265c5070995124628384908883142422044c98a121322260c509098112de28484b6891f142424744bd89ce13d225ac4f90969113627c844c890b140424242ef89fe0bba21cc4ff087111de27f84bc882b142c20a42ef89ba0bba23ac4df05dd02e623a80b888e711cc05c446f88ee02e2220c46f0171000e2208002887b10f4001443b8876000a21cc4390005119e06d82e709a2141c233807f013e14141e683e7099e1424247815d0315063e0f0818e830f07840c3418b83c2062a0c6c1e1031906660f48198928f0b6c4a349a183d226824e0c0e512f5263e18d898e92a707ec4a9496383c2258a4b3c2db12cd25260f68948825307b4094424785be091a155c2db0555091616f824482d307ac0b4416d83d605b20cfc1e9033d0a6e16e829a85330b7414c416783d6059a0b5c1eb02d51d160f48744852f0b7414b41f583ce07d2159c2db05650abe16d82ae855b0b6c15642b185b60ac24bfc0eb12fd25560f58954937f134c231c4fd08c511c623880b889ef0bcc1d044ab895613da22fc45f09ed249e1a082f691b721fc46d80931069227e44f826d04d2223a44fc89f04ea249a4dec1bd13770b0c4d949b980fe027a4dbc431058626b44dac0db08db136c04f84a308d926ce07389a49363094c152419987ae066204ec969013926be1aa835305ed13ee27e84fa935b036c16182e493571d943b482530ed526a620b83fe934f0e3413048ff91d6220c13588fe934b10dc17289650bf9268e19682f6833707a40cd414981e605224d0c3d70335267e182820e908b03a40e782d7106d06760f4819c906f0214054481f865a041a096c1ed025918260f38608821b20dc414881f021a2112414c939021220a241bc81d105a044441b48c3822a230a4cec12913370d841ae82f681fb03c400680fc933316e429880150b9d265e03a88188477088411d822e932b122422449938bee264c4ca870703021c324cac17502f21c824c9c5f70be6179c0bb85ea932310a41f3498f81e2004407e498d85f60802255c4cd0955117e266845e931712b4230c49908c1262602a809e930f10cc1a7898589aa13b4275836e93070d3c0f28139003e04824c0c025007d25fe0e881f683e710ac0ef80e7037e07ca4bec34f06720db24bdc43305cd25e607681f692ef010422d497592da1092243c01101f5010627f8486807b010405f803c89031424240497385ce02744b8c4d112df141c2334941928212da4b6c3d307a20bda4b5c32506c907e60f381f892d302d401a496787b2096c1574965893e135e26c84d692c70f3c041818a92c307a41ef83530849257e16d81e907c210924aec39d0805256e1c6815292b300944abc0ed007502b61bf82f7075a0e8a055c0ab017602b2271c35906f1129e25384f909c525561dc806d02d5254e17e82750401254606d80b905ca11bc28484ce88bb139c22e494f877e10924a6c24906ae0de24a5c0bf017a04b420d816c92930d64096494787aa0aba4a2c31312870f0c21244e1862e0cfa095c1ed0255090e16f824288fb138423e49418a1213a2259c4ff0965122627f847c887f10fc24444e189fe1382093c1ed024d11e627f8478927f135422ac4ed08a907de0f381f6927b007c09a80368e8b072c304c0eb03ed140e24785090a0517f60ef81f28bef17f4304817f02e617da304c5fd0e8a05c430445fd82fa05bc0bd85fc9187046408588c2927702f406280a88ac304dc0a085609273046c08b81111039) (ReplayFast.packedGroup 6 0x298e20c83fe94c30d344bb4a5f849a0de252ec08114b5027e06d809e94b7036c050414986fa052252cc38304c9276621889d8872b09b41ca4a57873a0772227c201089e006252ac323020d00de010803694a70c8c1a44a5185e6054a524ca49095926361fd82d880b3011c0ff826b00b22632527c19103a928160118a04931726141734059931601624bbc433130a270221dc44d08750cf633282b90cc1052e17d833c80b701141be815d00b625dc0a54a4d85460ebc14f4317801e086618b821894970f5c2004a4988c2016a523c3b91429122e1c183c5074511d60d4868288bb052c245847480bb017422e84a904010bb61768148867b0804253833c945307a40f58a28948b001403a800a948705dc0c085d4948304c409d86f2947f04e40a085d8947b07ac0f685bd147705d43364a39878a0c4a51bc281054528d60bc81810d2528ce2a3866b026a1a0a518c14102721bb2517c4bd072928b6006801686370c6c10c40b9804602e23c7c52702ee14aa3c6c6dd02f217620abc1e903d60e340ab478b8eda05e43a147858d6e05d434f477b83d207b436c445f80b6117c1ca47778f0a1e343bd878b0f1e00bc3bb4a2b8e3e04d436b478f8f0a033c0608777007601d4292478d83d207ac0ac81630f1e1e34514c38502a128961fe8a24944f003400c4a25814e074a507c0950c81281e182821083af0f8c04581d6938f0df41ca49c3869e271a263c38b140d0fa61e683e88983008c50744b981ca00844e182e8815303a4054440d8042131c26084b9099e08dc2068a18855f02241f082ae94470e741e348f1885623c2510c07f143f0f340c54a1d886e286250dc0d7099e13542208455011a00c2228c0e508a1286607282e88e67072407c873289230b140504415892210524ecc0db01020aec4ec82e4942f025c04c8818942b01b414d4a1387961cda504c2d3014d280e07c808293bf0c8c08242b181ce277a0cec089056206724ffc50913fb24fc01a443f8866039421f457b8af600d201bc0e5141600da4e2c9c5013524f6034893d05d127c600280ee8e1b0d8c38649eb8656041a4edc04f01aa027a4e3c13906d9270e11a89bd897213524d2c1470315267616080e111e1260e036829891e30b944c083e6906f008400f86f88e771f9410988f08e6f10ac4e1470d805204b2280c339027e10ac4e0870d09aa10442804735827219ea233c2c508cd1cc604082a48e4304a4093841b0d1d1c56096868f819605b2323c029138d113e22784ac80f7000c23f404d809a01ea25ac4b5087517ce0f48a0883e70f544ed406583e6019401e450b85ea0e8a158c10502020cb415844cd89961342228c021006910fe1a680210a1510f626782e880cb07cc126845080c701940318149087e10f20c6c07f0319114622880e10be5114639b845114061334390418d836a0632228c7370e6a191c0f980e908a21cc4390868f134a20dc4de87148e6b1cdc0f984510d1e25e439081bd13fd15ee22a847289cb0d3c00f84cf09aa120422a84df1306267401a44af889e13920f9c1f30af612bc228860913e107ce2bd84af0e6a1a3c22886090e4210dc4f589fd03e6069439d871507ae11444d28347080907ce21b81f2934b0ad416b89a5037e1cea508c3b30849283e1a8823494130f6c0cd8a07870e1092502c351024127f64f58a008e6b12bc22887350e760b5c05549bd8d1e10cc0d28a00933b044c1b647358d1e1cdc219857b13d61cd439081f393fa07ca39ac4af0e6311443044727838210b42fe44af8c8e15ec5018721086e035c2288a070e7626741a3873505ce12bc38a83d7080a0b443988727137a1a3a39ac451056a0aec20283d50e6912be0d3807f140e1cec1a380d708a2134c26784d109b612bc264896f0942277c186896d080a0ad4050809f005e28124cec99d037a1a3a4cec57b0e6e050421b80d71339281e06b81c1058a1c9c4d24a0388a207d24c3c139130d1cce03f818d879a063236cc32302051146228803d0db11146228824d0db315ec36c873313e31c84393c13b0d1d1b663998721086e039450144bb801200da228c7370866114425d81d10e42039c0d0868f027a2672043c08713b512ee39d873713e212ec39080e7086627f439081a113c6133609e868e89771a3c25d813312b21b6225dc4510d1e0ce40e587150866068426686d90976092c39385f3069a03844fac9d106d927c639b8433034215ec07287330e4205044cec9fd13c51cce41484508e1b10cc4ce89c089c70054504445193ea1c340e983d70e421ccc39b864701b6114434781a1068e09341bc84e3135e1b644f8812f13491cce3478733027a1c3439049ef824e04b41ae81068e67191c0d08a070e1b03b4228445388c6114a228c57b13ea283c39b86470d1e005406b8347129a1c9c0108a11027604c439086d903ce07341ac87150be60c340f0807f12da00240188451088201a403387330e1a0b744f74a1193ea191c347801501ae068401a845108aa123c26a849d13be1c840e687150be6078403f844100c201a403387330e1a0ba41dc816b081205140c54a0f8c8e1a3c09f8433002a035c2f98a0d801200e4505c93f05d1282609f801f01f200d44c1848108a1281e4ff8720940b0b2c16887350e6208541e7826b0549280e0d08a0193fa277a4ffc43501b227944fec49f09ae)) (q (ReplayFast.packedGroup 6 0x103221ec043051e10f41ac85cd06b203b435a85531336106c28a8169070a0a7c1e3455386b203b435a841b00da145e2e6851582ea1a7221ec3590086103628b85cc851f0d6402185150b9a0d642ab80dd13360d8c35d83610696145c12c86c300d20084102840d046e0a3c25b840b0879096620d82588a2f0d643648aad163a2a6228ac3590086173428b804306b20d8c35d83610a2a1b0c102824f041624ba28bc04306b2173414f851580860d6420d806d0d3a010c1ac84e982e21a32236c2c300a20b8c103c9bf00ed061e0e386228087010c23681870b8a081c0b785be840f063c2e04187808611b40c38175040d096614e8258840f11b40218785030f038457883630836266c0c38ae7031f0094251803a830f133c25b848f09a61314356869300da2a5c0b681690d6203dc0308145029a274c55c86a3016a103c0c7404388da2adc1b18043028211b40738af108360d841ac824f06ba0bdc267848f096e061c0ba84e8830f2b8c03681690e42082c2a98145070a053407b820513a624c42a58aaf016a05840c3404388da0d8c57184330696106c28a85170a9a03940108a190972134c26784d508c612dc22a8ae114ca081c55b80090062003c03684e903c6019c22080770086286c21d478582e21a0a12cc2590d33083c14b4689946a1e122a7c38d05ed11b658e835906c20d8c58f80ed03f2093c069820f08da171c2908433069612e410b8369066208aa236c1f901a603b421982e909a6133c26284b708da1a242a785490752154a344c69902e21a241d4868488db07e4069843305d2134c23181f5034203ac05e80ed08360a6414e862508da01dc004854902e2151a236c0b300ce187c2368696963f0d641b08312963b128c0fc4b1b871a0a1258cc6250b7e172402a85aa882b156409a867a828f051c20a4aff95fe0b8a236c0db058611b258bc05300a218b258ac96f013d2c4e03281810d9d06261e6818895332a640c0817d0b7d27b6291812f0a550b3e16789ec887710ec00c4b0b809e2c2a22bc45709292c4621882e888db11b41714b0f809e071c16682c5161b134c268846312de01dc059809e9617071c0514b0996162c243224b0b809e01443974b0980a6198a312cb090c4a1872584c04f00a21a1a4dac9b505cd2c1e38186c8960b2a84581c133027e1572580c63b00a21c2257fc97114b52a8e5518afd826604fc2b44ac395862bee099813f0abd2be6303813b0a5d2bde129828c8e9f06040ba874e882b10540c44af581c20da2579ca411539275606d81b113a9098613082aa95e310cc17442e188660b82577ca41153a155c547ca8f0d692bb60e1865895d717142de81370b992ba65748133027a1762574c607025e17821b4c43306d20ba2573c17b02ea19fa036c06d02d92b96109885495c71ab40a0854e95c305043568ae10d6108ce10b82328d331a5434c8ae1840a299256fc1f503f203ac0ed4933927e00c2274c6930282152224cc4d709320b8417482b5016213a2405c80b1256084c4994a7794ee08b24dbc055136d028e16282cd12e2028a233c42b08cd2b662b5813f15b12b7609e813f0b212b6e09e813f0b311c0e38181310b4d15ae56d856b0a4a05cc293456b82f205fc2b54adb8b0a01940b8853095b32b64032870b02f217c256ccad902fe05cc2fd4ad98e9e05c430b4a41948204f409f81330ac52b5e56b8a8d827a04cc5464ad795962b5c097817d0e052b5e303817f0ed92a3654685d915ab05fc3674ad385960ffa568c52f02621782567c57902621b5a14ac29504212b3609d857895971c7c09786d6948329042cb812f0acd2b262188ac781c20ba2562c521027216f2561c66d02721522560c5c5026e16f255fc1770b812af609b867a832b06540834abb80ca05ec35b4ab9840a0a3a55bc5c50282148255ac1cd02a92ace0328683030216fa558c0650b7e05e433f4aaf8a8e05043414aad82f21a72555c68d02fe1732554c0cb00752a9e03285cf02e21a7a552c1410ab12a8e39a8558954319ac09c8546953f0b441ff4a9d953a04e409b854c953b19c40a0854495371a0c1c986ae95331a0c0bf85c48c4b014c3124a97804a049a1b4c4d509be0da254aca95152e05f40bd8616952f01940c085f0952b1db438f817f0c0d2a4e346817b0b992a462ab8a8f826a19e2546c13d02661bd2355ca8d0376068c3554a8d8d4606bc35c4a8b8d6e01940bd85ce951302ec063803a950f207c1154a85847a29ca541c0e90075052602281489243210408c8920927b038449e44e5827e1392506c0dd141908ee192823a94270ae4509449181b612424cec42b133906761f0819c88cf06bc2334a75860229d2538c0db14e129a60728a6894bb0aec52e44e185f6138205cc1e501712a060e489f693e703944f94a2182262a0250ac3b914291c9e0da8a208a13036439342cd81b614220f9c2cb03e5021e1668086890f03c42434a81801a0c6407d4a7f93de04024c1c3b9130529f61808303084929ee17389bd046d29e606280bd014d29de192822094eb0c7417b4a73860e083a50aca1500da09f414c4a7185760b92537c0d901c6037c28f4a6d8586228a535ca6b14da1c6c027860294db015402885ea94d716cc31f80530cad228612982bd11410d6e1ad82f694d304e400f89fd1381299e19c842906d92996010834d046d) (ReplayFast.packedGroup 6 0x1e2e47788e504261f8a3a7c0db15fd0906120896a84c70e34131473b842623b2399c73b11d11c16457811311b9043e0878939116d1a2634485c48dff10cc4c2449181b6124237dc689157e173a37cc98515e11a6620d83070d320b82374c0810576027a36dc43506d9141e283887a8dab10cc4fa46d180a229b231cc0e7086e2802304c4f113c5125e1e58081057e0a920c6c2cd092e06322efc21310950b2616483fe8bb7166c0e3856e8b3f13f4523455f8b3e157a2ebca310bae1d922ecc0df01aa14ea2ebc1350df516962c8859d026e15922cfc5a50282167a2e5c93305cd166609b85368a63172c298859902fe14aa298c17b02fa14c22e5c0650ade060429245a58b4a1d0a2d4c1390c61157e2bf855f0b0516162c2878f030205e42bf45858b3214c40ba85848b4b04e436e45438a8606ec0e085388a87150c0dc857c8b3f04d436f455f826e157a2b4c5690ab91636515814102721b3a2b4c579026e15ba2a0c373087914a62948a3f0a5604dc29145298c0e14bc09a85e0850b0b1c13282848a4f13f41414503927a2c0224ac3830741124603f8afe88d717ec0bb860688631d3c3c5442781ce036c07085b2874f200c4928213125d0b86183820a856702f455440a381b6028a12cc73903821912126c62d03821b6a0a3c9cb05c103ae0a38043163e2b5c07680ea828f03ac126803d01d72c7c02180eb025e096409881330a6214bc4d781470a4a25fc28f81c3068e0acc294807f136e172c296414784b203ac0218131026614bc4d78531163e04bc29981470862147a0a3c533084e07941a587450c1214a40d085250daa0f3407c8527074e051a218c0eb008609640988531084e04cc29789af163e04bc23584310a5111ae16287330a06125408c846b13a9096658f80eb0bc6010c291813f0bc226bc097825912fe174c2d681c3068e0acc2eb807f136e172c2ee42b38832073420081f7070a02ec4d042598bca096441485ac84b303941ab85db004226bc20c834b0392005416680a3099e134425b896f046a297424882170bbe01e4159825b0ba601542ee412f93da04c409d85d881d72c7c09780eb008615a409882591052150212cc259163e04bc07580430ad204c42d4842b13f62c1c4d785a50b3e26b4267848f0e661634218c4310ad5140e0e487330a060fa22d2c043039204c407089af059a133c24787330b1a1b4403285a5161604645094569963e096409780eb0ad22c7c38280430dd220a431c46e981ba00545858064825f010c232812f008611940bf8b1284b32c7c021825908ca1ba437c813b15a91be63748043163e096423281810ac51ba60218b1f04b21194097c043025e04c44b3446588ca15a409d86f488cb04c4097859884b327ec58f80430696106c4bf80eb160e0d5c070806504b218e42b486f9002a070c027883703f207d405e81cd0dd2078403f809b08ca12dc220823700d2019c10186ff0dc2255427e829a84b3096402140eb81da010c0758259826209642b5468f8d1e07e2461c1cd03e91b562188ade8da3022446146a9857602044a8454f858e0aba218c41b029a0d4e0fc80bd02d503ae075897f163e0d4c0bf862c86a727ec58f835302fe0d560bc86cc86a703b4218804308320d2c20d86a906a60d5c1aa817f03f207d42ae86d1017602f40d08015097205ac4ec82170a9e0acc36a46a982fe1b5a075c0ed13f62c7c0bf817903ea07e407580bd00862b3c366841b02d61aa40ed49fb80862c7c5468b1f01da2a8c0bf8b0492cf05fc2b7493d809e014c32648c3858e259a274cb1d15b102e6461810c808702e41888042851f05c43494043851e173402180ed127a1ad2021c28f0b9a010c20d8557151e07e405e816d09d21a724e9c0ed137f2a4c35a46c5840a1b14174493d82f61a32498c1a10f0b0b0c02880dd00120b8c23684d101662c52362c9bd13f51af633681350a9102e605c86bd1532173a35ec0b90d7a2aea310c6210c3a069c34046218372068c31046bd81722a62354c14d135d172e1cd8419068e2a7a05cc0ed01711456126803c8173010c05c8a99082a1ada05cc28f0086106c28a867b0d9215642e7801f06a60d5c1aa89af01ca07e40fa80bd01d606843148aa70d7a07940b581450a9e0534354807f0f0a1b14034893d0172102424a818a8a2b14542a3851503ea07e405e80bb01a60a3c558868d06aa0d5c1a981a1083605ac0a2854f0b9610c420c834b0d0a1a0425c8b11042e133c159848f12c61a2a2e5c14d05ed14560fa81a103f202f405d80d308620a3c20c834b083605fc2e6852106a60d5c1aa89af0b8e12e41748217099e05cc24785c102d605142a7814d0566170c4b185ca851f010c1478515158119ce33986ac8f0b083c523468f817a05b2147c0430a2a0a3c20d835f02e224c43c2868f00752626030816c864f0c9c0824931817a1454021841b02e205b43c2403f80fe06b44c4402781d2009c125803e8f0b19b409b86928d770c741a44673826e19ca2a9c2d301551456076828e887b0c04189440d826e186a1d4c675026e1aba1afc683026e19aa1adc35f06b50a3e0218ac5051e2b0c0b88b04851f0d9c0218af304b307e405e818f883605b2021c36306c20d64021899b051e10f420682590d8617341ac80ed0d6a037c1b186bb086e0ba426984c5031e0ea434e440d86b2))) (q (q (ReplayFast.packedGroup 6 0x30c53e44c78186131a2f9c0c30be51cde0618974884b030c4a744218186258220ec0c312890b7e061842481a313ec1e340cd81021cda061c0c303f2108406880cd062204b416f40cd819a10740b6899285bf28bc3ce856905bd28be20e80cd02da108406880c3007607e409685f706222bbc16f44a5870a054a0a4c953094a0104022837d02920bf44a98a35095205e45174a3f8622264a3cec0d1018600ea16fc2df049e1e7251ec32307f20d2251aca4912a50db61a6843313ae25041b6431b81ce0c6a518c34305ed28ae1a284fa8163058c03a80b093ff00544ff4a2587aa2b4a511c3af078d0afe04082be88d3035c00a8468806b039401a49fd88660dba4e5c96f1395279e21989e687c302241f082af134e066a18dc13d063525f6196810492cf06f44d943b381ca25f214bc29713060ecc0a9445981ba002422c896686130c1c184470395fa1c0a22ec04506fa117201fc0db007d25961a7896485930f5416448af886e22ba4dac0db1369172e07285ca88db035423640f381b62c3a031c0f300c5236e06a8b0a86770bec19d42bf857e276a44fc9fd05cd0a9605f81f882cf0a940b347a58be20ce42fa43c187821092275c89f0f4a13aa45bc8b711b52876420891f012a222a3f1c0750fc5091e123824e807f0b0c01f481d802a03e440e4a118832100a500c3b102d926e620b840286db04fc1b6498f809e1ba216ac2d5050d1bee07286fa8d8b03944b9435186a21b124c2c1b51371259621a813706dd24d61d883c692570ec40b4490785fa0be449547a7882e0f1a3d2c8a504d624d23cdc29f149a0a6a255c4330102013c39b4413869a1b521f4c1b507d10d4e21b8a1d12ca175a156c2fd09550a2e1d883528467081455c828b05d2104c12884cf055a12dc119479587e210923a1c0e101ce181a39bc0db057626d230bc2c501b61cda307c31d063e1092306cb090b6e01542f842d98762288a154c2a905b1180e18e832313c117ee29f81350c6d169e16589468a9f153c2d3817502e21c7a2dac39905ed169e2f8816f0c0d167e0b886e08af7241c2d38adb1549153e38585fb02f61d0a294c57b0a51139e09689490d750a161428288833b067430144e3804a04b2087c1a1021a139c08744c387be067a23ec2f306250cfe129841109850446088833f08fa263a266c07f036a028222fc59f12a910fe0a0857285bb0b74508425784ae153a058c37b008e117a01cc4310c2d00ce01980b100710b6e0f1806708dd0a9e17384cd054d06763ca8613033a0c44308419d8b9203b429688290b6a005416d85dd150229a430a84e303390b6e076852d105216d416d8a810c290b6e3ca8613105216d40f3879b056a0aec30782db07aa10fc1ff839913361094130c3af09f6087c130443f905216d43cd82bb0c1e0f5416d80ed0a5a04fc00a87950c26079c1988345087e13ec306836308491e6e076852d105216d44e781c30bdd06762ff82b5057607340ce860e8f2b03b429688290b6a172400a80d71622135422a879b0bba2c743ca85f88f3704c400f80348f2b05cc2f7478382720d3c2198985085d1bee21984e5085d138e06b84e28d7b0c3c17b46898df61a22211c2f1062510561d8816a82ef1e543d3879b02ee04643c141778f3610543ca842302ee1e9452f86bc8f4b1e6c51e84148d7b1e6c20a81eb026e145a0bbc1ed03ce2a740bb8311152110560f481ed03ce19c40808a0082ef07ac0f6841502ee1af23cac79b03d207b40f387a50ef61e5450081090ce219bc0d1866a8f4b1e94509c1e9018203240f38a2503a928063bb811f0f291bee0f786fa916f22dc407809710591cc6078800d087115ee0b8855e895709a410084ab072d130e15e87308817007c2bd42a5817a07e2146c40b0812094c14682a50996130a4fdc08913f2269c1f0819a810f0f8404349f9811227e21ecc3d907ba0bda4fac357087927b618183b305ed238e1a682c311c527ae16281c113e5278e1cc835a93b307ac1d88424939b065c4f54389898e05421c0c3b3084a0e2414d437f87020dfc21249cb81ae072400a80a08bfb06fc2fe45d781c604ec0d285fc89f70eb41d582f6885f10cc50c43bd885e286426984d509f6137c1de841306dd0a661d782988b4b175c2d24309861210924dbca7d0625163610988ea8ad316342b4498b825a0d8c170496b851229641414967885e0dba4a8caaf0d1924f618982f3074524e639d8305062524ce49c8933028204ec35f4939927216422d3c5a702761b2249cc59d027a1542499c6af15ba1d92483c6b715b61db2401c80311c9239e473871f027e15ba473c13d159921fe179820e90f721ec473890704ea21fa497c2f1069111d6355868108ea1a42492c2d1080d1be621786f886170c2c4b648ff861a25b2476c1f9017e2522471c43301b6262a46ec301147122de04a809910e522be219842b0edd176606e85d880db0ec403642cf87aa0b3a424c3b900d91176079845c80c7019c03146ff8dfe2bc2103c0e1040d1e3e13688488a0f1e3c28388fe90f721ec441826f10e921ee139827111d520de012803a901310cc4e6836c8db7089c201431b93c613c436d401180220c6a3dfc8090f761efc13487c6901320dc13a826b101120de400826d0ff5200e482827510f91e3e47f826d04ea238a1cbc37b072d1cee470873b0fc1) (ReplayFast.packedGroup 6 0xcac081410d821e02e4382810c824f06dc0e181c50cb9042e458882f022623a2075c505017304ec07580b9021604f40998129024e0d2c35d80bf07f207e40988a308267042c09e813315de07e405e841f0a4504ee05c813d01d60c8c0858a530ef60fcc3ce85f3146228f418989b7069604c6085813d14821c340758331049e2bd409880090f7a20140b188e6826304f4085859702f6239a097c42103b5042e075810b03f202f4097816702da0e1c218412f821604bc0fc80bf13920c44098412f821623b44ef80ea82170c34188810b01d60dcc08b84ff0e1a03fc210899f13da0a840758377074d042e09e8311021607ac232410b81d60dcc09e812f0622042c09d830d01720a8416e83f30f560752085c0eb13be0edc3c0807502161f5209dc43101d71b7c34c813d0b3e07e405f81270e1a03ac1278a8702760f142cf870d027a03ac12781f9017e04b44cd84190836049c41480b9032207341c782a904f608ba154c2a9045d1a6609e859f02761b7c0fc80bf025a266c20d870d01d6093c1e383830d320e9a36fc59f017204ec075813d1492215c390892b032227ba2f1c1ed025227344a145d581fe0644274c23f02d504ee2cf80eb027a13a4075813d0275167e075813d15de167c09981f9017a1b7a2cfc0eb027a1c0a08cc275146903ae07588ed0b3d03ae08c859f062203ac1508a3f07721c522cfc31102320a844248131827a15ac098835586aa17540bf859e823304644a6899e8bab17542f1411985320464405413d81da04f23b6cb170b5a01542e9460387de253a2efc5b102e616ba1b0c323147a034209ec13d0a2a02e415980c106c20094301803b0692034c1f9879d129e26dc1a5894f066228041efc3690a9d0a663d985df10a5066e189892f07e6253a09ec299027a02e401e824b06c2009454184e3152e106c20c899b03a606440cd83c7071e0a7c12d827b14ed0d8628a8299056628041b0429981d61454159841f07bd076620d83c6827b04f428a80e9007600944248360827b02e428a82990eda03040ec81d308320f1414e83af10920d8454b899b03220e3c14885150a9e04f453587930232224c44c82130f891e4e3d488110426204a14cc76d007a0acc125899f05311db628a80eb10920f7e271876c83b30f0c1878737128607641edc3db07be1af2210c1e905be10843c94583882e160a36fca010a47148c0b886de86c30d8457447c381f21d4a1b0c7c306c1208630783488e071c0c099817f0dbd17560b985d48b070cbc11f4465825e276423240cf868a08fa060c0c1019e00ea0cfc7ab033d148e57d8582827f2c24306861082672b4409f81330a451b7e5818ace8b07160c09886de902f005432247f594a2083a3e8c0e9014d1f0e2a7817102f621021fac3f505bd0d86565813d06c11ed61a083f30f6308fc16f47af882e064c0b542e185220b8214bc95b052d1eae18f879387b60bda295c0e10a551e064cb87b28efb09ac13a885e8db7204440d8269102d0aa6154822a8be7294c0e68a5489cf09d41398928876f21b408588188187030c1074329912e224410987c2847f0edc1da82f6840f0ca416f419b87320772092c207158d045e52a8128822b0fcc16f41099232244a05cc125021202e408282f1065604543d887af0426248441e899f042208fc424819b01762a240fb8a58822b049408480b9020207a4082832b05e20c9c08b8115109a1ed4109886310aa084414982de86c304cc3674109824a277c084878111761f4410987930fea0d844604109824a277c08481150efa1eac4108213104a208c413836186ee0c145428313083a0c7c4db4125824a0d843d887af0e1a267c109883c86c30d84386899f03ea04944288857025a0d7436d8910849309241074125822e0454092884d0f6a1c344cf8ae4824b04941b0c4ff12920c8c52a80c70be504960fa885110ae04b4273841b083203ac1b0835d0b6a0f1c36d840305a2049449948578196107c5244851804a00f430186da908f0724305484182661b7241fca2f0fe520f648d8119107d1ec648a811910791e4e45f810b108104960848115108e209442d87b104260494134885110ae0a444c547818f02042c3c946e18dc205d42f148bb907a042c45d47f5907e042c45e476d8eda2ba20cdca7f020a066c17a8152827728c42bd853102fe04ea3d7c7f502321eba460c91711811f463e8810b0f5d296651f8a48936f26dc1a44a498a9e28c409e813f0afe05c42b74a31946204f457c4a318a5604fc3034a2f80ea22324ecc585030205e409886dc922f042c421476d807204f43b6813302f21b7236dc4e7025a106407583610b6a1b6a488c9170fe2084c48849b789f61cda2f9c3730be51db637a81330ed917ce18685f305ed14b629689b70a4a015428f49b780a2014c29c452d8a5a15cc027853c91df03a404280a686bf0d7c346446b854221244c9435580ca0d542e9413b827604fc38f40c9819203040534431861a28c21ecc3d9055500e6218846b0071107e500816d06060c4a1bcc29d0536105c20d841f06f2253a102c20511dd25d6263815282230c6408849198fe6084c48c4961834a18e2184c3d7039a100a061c0c306110f0606183c08713030c1c4460f8186183a3cac0c30f29250e06189428703030c1c0494f818626da1bfc0c306fd251606189d88f3b)) (q (ReplayFast.packedGroup 6 0x1af2053c195014d188e1068a468c3f035c00a89c486e70fac1a083730c3b0dfc3d5461b810226c22d5c31115dd10fe21f85aa8c130ec438a45358f5e076a21fc6090c4614d407080090c52189c21784d508aa10fc58e861f02e2187221fc61b087e252a314c61d062205fc3144459803e0d3c09c84588c4703b4304c62302f61872278c2070f6504de09b860912c90ac609b896509e20ac216eca2b068a0b7228bc517026e28ea28bc5150a2d167e28a864f02ea17342de859f0b8d193e34e86950cda167e4b28941098114a62948568881b1c3412743dd951203a45044307860e285c2cf4307911a210c04a892284830c1c12042af8cfa1ae409b86ca827b02e42068622826704cc15783dd0279192605c851515d50ea605c83a88c270f1449e435f81720d7a206c40d0c4d0ea61d486be83270ffc3ea8406824f049c0c944a7873a24920d8ca070f15064e0d8819287bb1a8c0d68622855f129c09e42ab855e207c08383dd055517f60ee81d30a570b441eb83fe81cf039c29542e988560ba214bc983052d17ce2f38558836319240d845e781721cd4364452b81ca14aa2efc0b91465176e53785b28b9f0374018435786ae019211fc0b9047d07160e286aa871f079c1c7442d885a17f22d4c1cd14950cf605c881c826304c419e458d8db20c2452944f58dc21bd226cc38109b1130e50886ba81f70034513899501f5129e0e181330356193a235c16d019604aa22ec691058a18720e2c1b7035607143aa443f8172186c09c8626812f025c2f9440b81722a8434643ad95da1ad21c6c04302522bba1c0c0e1094d04f6099870f027a1a0a1bcc0b912a10dde09c858686cf0d9c441815f11bd0d9e0b0816310e50d5e31f81810b5d0d560a085a8812f025c50e433b91e616343f342118be2149409c85d2813308444174097812e026440a431587d6253a186c4fd050d09263df802f04910bfe397843f0e350be638d8751035a195a14cc64710fe13d2149c0c7017e0292123c96d080508961128246850b0794205417382e605c40bf869e84f705e42df42498db61df43c7884e847f03944ff42119062084c3d6420f92da10020ffc11f0ce1059e0ff81670b6507fe0de884683f7184c0ce817d0bdd070647f83fe833f0eb43d44185801203944b98ac682cf06fc2dd414b8c7217120a4c97d0459016e188805a827702e4402412f82ca179a02dc05b08d6016c15b805b061a02e43c5813b1325016e186851503ce07d447681f9105202ec097805b06ee0dcc4ef8149054221240e08975033e076a0a4c8f7074e059c09dc8490421016e09781f9017a23b40f3830d0a2a04ec15182a1109215ac1aa829302e6002415182670542079c1b3894d041e016c021838105ee0c540a5897d020208b40c28a3704f605243fd87bb0f921fe43ff88010fd207fc17f816305f211720a5c1fb02961f2408f87d283f71f3408f87d680b70a8c133873300b607ec18c87ce82e717042e781730b7d07ee399814b114e23142ed81650b8105260a587c50fda0524406413b825e0c3409d4167808625d419d8781103220e40ac85be827707d412481e70a2a0d9c4a6820f0532202c19d88490d1e059c1da823f156a0e8418a813b050a052c0fd85508677010c2b58975005e1f2c3e087eb02b2059433f424991ee09243c541fb8ffa00bc425412f83ea20a40f3830d01720cec0fd837706e61cec47b82a1038204ba19dc849054208443c541fb83f202f405d81f5105223b428a81fb0bbd0a4e0a98975071a0d5c1ba8a7306f107ee28a856b0546099c15080b903ce0c341b3894d041e1ccc39d837512ea0e0417b831500b6130c0ed83e310220cec0fd405b8546099c4be8101045a061451b876700120a4c02d4811905e044c45845df817220cc3d8856b133200542ef4293842621dc4798149118d04be149812e900b22044348113101d176e3ee807510e9150e2a185db0a751f8e290855902f215223eac3d703a5129e07280db0a3d0cee253833a8f7b005441647b385be1e741b247b18fc621f23d5c79d05ed0836424820c8f530ebc1084795847e05a23c9c0b911d2234c08d882e8ecf1f743f387b702921f6202dc8eb10ea016c46245fd817217f239bc3bf0e6e0dfc1d24747817206dc4d9470581720ce41b54703869e1b5236fc025020904c616182c102611a6617a83488cd30b44117458380ce1d1a062c0c502b90c9620d8582840f0c9410340cf819e010c3ca4649839206f4391462b87621a3a310c655098218c2306c1eb0f6117ce48f8859012622722cfc8610126228a291c27502910a1658d828487b3268c116426d91b2046c419425b84b60f620c3c90511ca09bc480413b84ce04ea0aec0bd014905260ae8148816309b4058413382661882093c127030d04ce0db81328a0b02e44b0438b8172299a0a1c0b9028505461c5815089ff099c30640438172010a139c929125a09cc447421f843e25aa232c07f13b510c611f816c884305fc3b343f382fa05ec30942dd8b6a0f1a15bca9915150706493896d05b9064e34881c10d05061e15b81870d7105460c9815086570cac2e243b786fe0e8a0e0c1c10c390e3e1ea82de870f1064202432b8ba207042d542b7837606e431542a991de07520d8c1270c7e06fc324413d836218fa09dc9a709d504ce0d281bd0c7904c615b8668821f) (ReplayFast.packedGroup 6 0x269c424895a807700ec4f04143842621da012c0430286009411682b501da0acc1a5841b02da14542a7814713f9009612580ed0a2a10641a5841b03d200945418427031e010c242418f8566063a0a1c24b0a2a0c0401d8a97028507061c283a4836706cc472417d878a2374211847d073d05ae1cc899b128905561aa85988187030c1f784a5128a0e141ad81550086083414b81b0818712940b583ef0c1a0e141d18115018605541fd83f90a4e064410f832482d70fbc1c289af0515030e0aa838507de260c1dc811506b6030a0aac3ef00b60f1414540ad8b7216cc0be85ae806b007c01a40a7814e02b41fb83f9015502b602d80ad05ae029c1ce8389015504561f7824c815b045405380ad06220eda056c2d7022a029c13980ab07de0934056822d045e0874127411584e604540aa8375049d055616b822e822b029c4f189f4814f0b5c4bf8115014e0f444c940a786620454139897f014e039c02d854f022f10cc4e8836a814f029c139897f068e2bba08ac0a704e625fc08a8155022e2bbc021834107ea24ec2184155839e02aa08bc11512fe29e408b82d502d6055417a843082d721ec20a8180822f13f44aa816b09d20ed41908116822b029c139897f080e26a453183d1039e07045778114822f0b3c132411590f629e40c0830d02d5029e16b811506ba284408b87210946029a08bc11500860d64139897f0696039c2254115822a0b5c38a89a91372073c08b411592fe264c14982d707a228ac08a4293852604b20e0c397038109ce16b8a890fa10326139832b0192228a244c3bb0fc50c7e53a8313063e0bda243c27d09150c7e18f826888a7002406e845300ed121628a844b8dfe153a039c53b00e615ba102c44b0bba0814376817b0da5081633a85dd0da612144bf8633009e08142b281c301820734372807f0012187a242c6fd105218cc2ee82050aca002407986d288eb02dc06e44658172259a225c0b90ce90816102844b106e128c226c44d0bf205bc2f7444d82f605d4384444b889608140f785150751112e33a82050c7214140df81bd0dca1bf44228632840b03b437681810d5e1c6c05c819d02e21cfc036870d041a1d8c14f82050eb510960d68464881b02e419c8808831701fc0c5410592c6062c03f866081b310fc06c80d70a99016602c8104838b01640e2412980b204a218ac0590629091e02c8246873f01641cf43f580b21ed21dbc059076d0f9602c873687830164410420780b2081a08ac05902290e5e02c83f487130164301419b80b2066a061c05901850dfe02c83c086cb01641c442f380b2183a16fc05912850a2e02c894e84e301641bf426f80b2131a134c0590849093602c82de83ff050431c413182620aec16182c50ee507b616280db059a25c426640c984e203220f5c1ad0181037606e84ba8333054c0cc410d916e043421f41e980b213c20f3c1450515075e00480f282ef26041f2415780b21e72097c24d0d9d043e02c83bf061e183c2da88208183221c3dc80c104262224446888b060a0a5402d841f10e607d42068528819309bc08f40c18f72016443980430172221c445851512f2084c444888d10ca138c182864904960c4c106810f0a2e07fc435409181b617642ed4073835a161a02cc07300b207a40f681010f21016602c80730f321e1c0af81e903da1de403a82f280b30164039c0c103da079c02d8aee80b31e1c0d0877700b201cc3cb815902ca016c1b2407382ee07a40f3815714521e7c13487a3008e0bf44a984a9097a058c02e81d7072d01663bf80c10f0e05dc0f38a130f420244039815714521e7c134805901be03742ec859105a60322039c7970f0e1ddc0f5815900e604ba210c04500ad0d960f581ed03ce1b3438381370e150d860348582865709cc2738271126d0bce2f485d301f216fa15ec2bd0c35096e179825a8077145401d416782ce0caa067c1eb019d0bee26d81e5131211ba16ec0f3005e236a082c94f0f3a0b7201dc323020a0bec19186df12ae00ec05e80e903a617541b283230dbe0bec4ab836113250bee4ef82fb09c600f411384c2883b1dbc162865886cb0d944ef83eb804a010c096436593be009419183310076256415980d306ca05b4271834b0daa153a1b2c9ed09f60a8217dca5307d60c8c3bd879d0b6a0c520a1c31d06c900d60728a0b0069047e45288950f8e047c02d87890426226c18283131106043e1828043083a0f6c087870d133d047e08f886e825325b420e411f90ce220c02187c7103600bc05c805b01ee28b408f81290892112c2a28489090a00f4159824b090e050c20f859e848f0c4418782470389044617d8110874311f41d043738cb20d5429d42698f4609a43cf431586e60c520e2c92f08420c4a0d9c87d04e224020d2c1c503661c8c34881a50e2d06ce1f18475036606fc387444593661642210c3c31041077e0f181df0d250c6e1a6831a872b0dec1ca43d3860a28e200bc0750b5d003e41d83d30fde221445588d10172010c0178a45088a243c2268017145a003c45c890d065a04143ca85e309c615aa1ffc829087d0fce2a3852102e215221e9c1f511a2242c05c81f10d06057c44241b5879a06d430b439f878a0a041e9839e83f7003c27084af003106060fd818107e610820c0c06503021c6a107c30f041d0f4e1f6861c87a30ffc0cac3d307a2)))) (q (q (q (ReplayFast.packedGroup 6 0x7bc0ce81710b01067e1b889e9042e0db432f414783b20f1c3d3807d1351035e040801f08d1019e0a38249044a1dd4308823f03e2198c0cf859d016602e406b82050486007c229806710921d2a124c611163a1d2c0b8872e848718443b8806903e2198c0cf859d0166005405c80d7040a0a1403f88c30ead08fe30881f1161108960f88663033e167411f80b283e3184439781f102f61d920f8c1f10c221cbc05387750856067c2ce8ac70012133c26a80b702b2123c22a815f0e8a037415e87568417039444f40b781ca2b1c05b8124833f03b40a3c7650c2205ec39740d181c21bfa02fc13307ae049a02bc1f9017e03b4068805700be0c741a182f3033e0892068c1f500b6066a02fc1f9017e015c1788321063a0bcc12183af04160e9a02bc2d901a1000622384610842017c133827500ae000402d82fd0602002c309800f028e0924283430184ce184c00781470f7d0bf6133826b05fa1fac0a3880685fb09ac18082fd00150c0613388cd028e23ea17ec267005e21740a3883885b3016c16c83a1077e0f0216cc05b021e0c520d7c393079a06bc4ce423f858a08fa0aac15506e50aa61a68433097105560aa85fa851b158437381350b15097e28a86070cb2013c38f41f1817202ca0f3c417055102ce55580b30d86173403486c9137e07c421f82fd0d96079c35381cd04be0ad416882cb0d7e1b1c040828d135a134c26784c50992073a12fc3d7087e173405986c3080625741cc86bf0c4a0f8412e88a10d8d079e34681f1087e26fc0f3846305b1079e36481f1087e06b41808409137e124c12f818b03ce1a72180c1f1087e26fc2e6868d05b2118c2698ac685b3173402780b30d86038403482d900ed0b9607082e512e2109217ec68d000617320f8c68d03e2173216cc009060102ce2e680b30d1a07c600182fc816702cc36580030d1902ce059868c816f02dc4b940b3887e02cc35f817b0d6a03b42ab893103e902ce0b8817f0d3a1b2414e82d880571734346802b02f61ad2015c3ff0056274c2ab402b8b9a00ac15d86c7058a1b2c1ea830300860c1403e8292805700ac0f886b5014306840fa402b8142019c034869d0d8601b405080b30056022c36484d909a225bc4ed868c81430284182c6c902fe1a32050c0db0086002417184d309a2135426d846312de11540188077014200b450d82db03ca1a74304867886071afc4df81f501da20a40d085570b9a1e1421f430181da155a17ec0a70d950bd63b68204857b02d450f427388da02dc1d941cf857a103c0e74165878a09cc27b830306020452020c04502ca01020d4c66f0cfa06a433842ed837206dc21f42eb873a10020a4c24f0e1a0522156c2d70559097e0d6825e85bb0e7416442d787d6192204ec0b9002a035c04e42bf94ae17f2157c0b90c3d08fe11f82cd016a272c26841d5837e18e20e4c0151419071e0e480db058a0ce420684110c2d048e0ea80a703a504862dc817b0cb503f612780b081e702e415740ef817217ca03eca2b0499009e3d38007861e0f92001c0c5000603b41f9800901e60ffa001c0c507fe10ac56384d112de133c24080c502fe0b5c58e817101c2009c0e3804f057e028c16280f308ce26d40268007016a01f416e85590a1a143c2a285550a960ec4001895f08f611fc1a58123024203bc17580fc85bb03b406242d7818a10ac0138009143203cc26784d5087e123c22a80dd016a02dc00f812502b2057c3a28a1f163a19ba062c42b004e0f8c16b800902e2286401b80f309aa0adc0bd86ad087e115434980dd0762007c338836302da11ac0628a4f12550b5e070802702f6153416b86ff06960d3c271867085af1ad428a854c804f05fc01380b905ae0b740b8869f163a179c076855885bb009c16b826581721b242bd86b707d62af2013c265105202e4070842b05ba0bb428a83eb02f61ad43388af109a612fc0b8869307ba0ea454d8053058209dc12880270d5a188c1a886b085db02e40bd854c85bb09944148043017200ac0b8817b0d260ec438a85aa84cb02e421f82dd05da02e402183e307e605ec132854c85db02e421f804f038e0f8c07681dd01810b5e28a80b90ab20b5c16e843e85af02e40bd88290d6d050605c81410a910ab605c8ab70b990a5658c8293873a0b441e841418d26050434e425f80fe269204bc0ab012e10fc05c80b082c30e1406183a4816323dc43c805b02c21cec12f830504e6256c058887884bf23dc39d841f048b0c1414a40b191c223d43f088f905fa02c439d8183860a0a4a058c3bb0161058645488c902b201140b287e100b601d4020848d03060eec49c40cf88e6120c0904091844a091202cc3e307ee0ff416582d1044e0164067884904be235c47c88e111ea0584156405987fa07d41a383f100b20fc417482d701220b441a3833105460b7c1a583de85d3089c01e409f94d60302037c0b300de027a057c2f10525023658480c0806302bc05980b5001200c4046807684b324fc06e412f85d218e42a1812f0f060962174c56f0e3e1e0c36742d58cd6151c3c1868c859f173429087830b790aa60ab8292852f0aa4055429380b60c4a145c3db05bd010623c804105da27c2139c05b147109960fc81f5128a02f429a421f85a20a8a10ec71902fe1d7a0bbc2e9085605da0f4c16f0b81073e0348af6831f13d4521878c828f) (ReplayFast.packedGroup 6 0x3b428a80250c0e092c300834d014e109c37f4025805603b4012808d0c7e022438d851501da1c7c12588e30e310226046851501da009438f80e10056028c013824b0e320d3437c806500f30afc25340258146029c05480a3004e03b401282b5032601e41d8839d14d6027c08a834b0112038401586fe813f101402f80c0804b02240548079004a038401580a307c603b4013897b09a6133c25f8481096e027c0d0805f0356070c20082eb128a195c1c889e302d629ac13c865502d218c431081111409027e05480a301da009c04f82dd14d60b2c05b88a2813f0384044807901520ec401580a3013e02dc062839706961bfa062c0a301da009c06084a714d502de05180ed004e026c0c9409f814600ac0768901126a0e744c6809e81130384076851501121dac04683ad0cb2263c15d896f09a20b8a046c0a70145022605180a70a2a009c05480a305ba019c029807907aa251407683ad0cb2023416181d30112092c16585a70da20b8419440a981da145454a824b01c200ac076821d069a1bfa03cc0ed0bee009405180ed015201e40538171021a02dc39f82cb0da101e60548025014603b428a80a702e204342a780b714d61cfc0e18433058626d403c85a705960a7c1488328816f03b428a80a702e204342a78741038612aa054c0a3073a03b401380a705a2064a012c5150166038401580ed004a19c41a786fe804b0094271402b8a2a03b4156812d02f602e428a802b01da0fac21982ad025a05c4125814501c219c4349835110921ac2051c0ed014604b41f580f28147028c05480c5049603b428a88af016e03a40768515018e153c3a1875d106e1bcc1a888490ed1031e07680270672031c300834d0716126427740c781c203b441b8168816f03b428a876f0c16092c05b8760818b1454062817b018e1ce412580b70e51031e05480c501be10b424f84d701da052456340c58152145412580c50bea1e942f885ed037e0c6a062c0a9036e18e2054c0ed015203142df85d10376052a062c0a90a2a02cc0bd824b0d0a02de1a680d0815303b405b40a381da028c05480b78d06171406286b88147028c054c0ed024e18e2051c0ed024e07742138515115e028c054854f0c0e1dbc20e808d04be092c5638175136a03343ae820d09a61d4c03c876b0212131412b81788153028c076812703ba071c0778723009e0302051c0ed0a2a19640b7865c810b049c04281a4804f03b416c80270a2a028c01dc1c50075028e28a82b3083e009416c802705d20a24143812912b60c3c09b403b844e0a22013c0c9004e293401282df05e614540ca8348804f14540648025004e2a2403e8227007603b405b80a9018e0c1c05185b681930a8c02b818102fa0a8c17480c882fb145449e41798a2a1da414f8069058e08ca0b7c33902dd05d60da82cd09a225bc16289d5022606320b7c427049605bc0ba81c708261d820bac4130d5905be209865482971454156814a82d31c0c20986ea816f0a5c0ee407b801202da006c00d00f628820b3c12d06f105964eb89bd1381058600f81390765056e0b1815b10e103ce28a80b905ae000c07941498a2a22ba0a2c0b90ce504de4c981e702d104c614686e306ee0a343a9412d8a2a0fac1af4121824218fc2d781750c75048608685b302de16c2086c17b02e2192a056c357015a05fc09040c783ba049c41f40a3884e059c07782b10146031c2de40ef8c1617140e385b2818f071c2d640af840e08b2051c619026e179204dc3c500b6026c05180af021a03ba057c48700b60f1404d817d087a02bc16c870d025a093c06382290442169c1d0410d878a0a841e2809b00b60f4c15180a30172285424480b3059e1e0c0bc866c8147059416c805b013605f411783c50546154c0a4810c8137026c28a861281370b6404d83c5050209f4544803d045a251c057824b0441026e28a83c5074100c61858268805f278c08a40219052008432081ef033a18ac0b8864c804307bc0ce81f1001220a40f7819d070207c40188067005e013c395842f0c56140c0f180691436007c01082050e1a1c92017c06703de0674098820503ea2c741b0842f09a61344231896f00ee05140d080b9005e028c04d807f044a07343604145853e21f2098c1ef033a04e400f813106c2114a098c131140224ac05e816103ed04c614f8934806307d40f881ef033a20a41c08031039a04c434380030d8104c6033882903e206840f7819d070200c40e68131086607b2098c665087e140419c82b5033e04c2018c0670062190421f843303de067450c817109ca193458e82048063068403383af03de06740e4845f12aa08340a2842f09a6133c26a8463091e1154018807f03160f241268363040a007c17d403183421c44027800900620abc35241c980ce07bc0ce81a103ae06840338433075e07bc0ce823f009e0334121874d0e920e3c34b80430391090e0f78171033908fe219868703db02e40e441d788660eec16282cd099e134426d848f12de13740eb822500fe0f342338985031a07b439384f9132214743848049138e0b6c279801d0e61089638881710e79075e16684cf091e25540a2872703ae1c420f8c067105214f40f885a1038e15420f8c1f1039a20a429e852d0ae603040e1855083e308941028b1d03e10896414811d0b1214b42a880b901f2040443441f18ae6)) (q (ReplayFast.packedGroup 6 0x12dc22a827902f6195432c863102d2188422886fb03f5008e02880350732005c4d7899b06b60d2c15a8055014e0e44030802302f603b2011c1d700a606e40868073026204b421982e302e2008c26984cf01de29ec25f84b7040609dc11a8251042e27e4523803d018d01861fd81f480a300d4053805101c2070c0ba40518732005c4d7899b014e01442db87830b59014601a81c30732005c4d780b3006a070c1cc8017133616f415a8017069604e44bb40358732005c4d7899b06960ad401a818103d625dc2f840358732005c4d7899b014e00d4322862d014e03cc37d843e806b0e6400b89af13360d6c1a5841b056a01541c8805101aa00d4084810b026e079401182e30866134c2678a7b098a12fc264820304ee094416580c90d52073c030829b031500d606a805500a20e6400b89af056a00d417184d109aa25bc22a809d016500d61cc801700aa266c15a804301aa0144171843304e6136c01a8071002a023c110866a802f0fec0fa83ed049a0fec03784fb128a0e640cc80ff00d60fb41bf82b5073a029c0f8801710f901be053813280d7029c17683ed049a13ec1d7894507f601541cc839d014e04cc0cc80f7065a03fc4fd821d00d6070c090406b887e19c40ef816f01b21a4c35886b3003e01ac040847100de132c19f405580aa02441ce8021128a02a2048c3990052015404882b5080a0e74010899b135e0ea404981a10c71024e1ce8399135e019c219802113360ea4053811114d601ec0ce4091873a00841cc899b135e0ea4033834b012225dc0fb4091873a0e644d780671336081401080a70122045c32b80e3086a261c1734091873a00841cc899b135e019c10280910372024c0884091873a008405386410e3602440de86868127261c4f34091873a008438d80a70c8206ac02a839900fa019c0ee89f313ca0ad415d849d0e5a137c130824d069627f203ec399006326bc0184055873a008402a871b014e19041eb8711034e0f5439681ab057627cc185806680ab0f5c1ce8021014e015403e82f880ab0fbc060839d0042029c049848f09360f5c1f7805503a6024421b85d702f61722049c39d0126008602d80208127029c1ce83d707de0154053839d07aa0f5c1f783c900fa03040488159020902462ff804f0ca101f60d181b90ca1016616880c480af0ad40d9403d84a6034201dc7b7028621d201cc6c5085d00d627680b5041500a6014805b06920c8c01a80fd0c8e071402b8699125e0c7c0588227030e00e4073805b0662019c3818204807300d4058802900b61a64497831f007500d6014805b06920c8c0e28057040d00a602d802901fa00d42a081830122079c065816d00be066c0fa8038805300d402d819b030601640148025012d00a6021805b0052024415281c8806b016c0ca80a7066201f41a58035007a03641b480b2807b00d40ca807d00860d2c0538331007a00d402d810f032a01f402180fd06c601640a3824703420d1435e80a700b603f4198809313d2027c31c86f30ed6043415d80d68127016c08180b70176024c10d825b00ce0b0c4dd87c3116902ee37986e706a6037a05bc65901d20d4c329403580b6043c0ca807d008603f41b18059028e091c0d0834b014e07e4184858d01a602ec0f98035016602dc333863701d216dc329801f1406115c06e40b780b6024c36b85e10e02037c027800901020aba049c05b0126055406680f9057622d2049c05b002a0cf441a82bb0eb100d6198836880530d8c01480b6802f039c0e98a6b05ea0b8c21b813509aa18e401a845502be024c00b80f48443079400f846e80ab29ac17c80c080570d7c0158054816f00ac05b4039805600e2016c02b0059017e015805e812300ac04840218056008207ec02b01f9087601585aa828300ac0a0412f805604ba108c02b05a9081e015838c81b300ac06c4073805601ca0fbc02b0889039e01580e683e300ac2ef41ed8056102a0f5c02b0421077601582fe83af00ac1c041d3805614b20e4c02b15dd071e015855e837f00ac2ec41b7805614c20dac02b0a5d06ae0158572834b00ac2b6419f805615f20c7c02b0add062e0158574830300ac292417d8056156a0bcc02b0a8d05d6015852082df00ac2a6416b805615620aac02b0b15052e015854a829300ac29b41458056151209bc02b0ab904c60158562825b00ac2c74129805614ca08bc02b0a7904460158590821b00ac2cb410b805615c2084c02b0af103ce015853881df00ac2bf40ed805614ea074c02b0a7d0386015851e81bf00ac2b340d18056164a067c02b0b35033601585a2819300ac2bb40c780561652062c39d028d01560aa85a5026201540f540a38fe61f6c3f8809b01461fda012c025049d028e0fa805b004a03040b180a2816f016c04840398d1200e42c286fb031d02a6226819d0e7e05c438d4001800212b2051c24f0e1a15a204fc4270c72045c32c408d8172233c41581131159022605c810a80df0794067405f8e1a03f201ec4270da900b62bc88170165009e17384d112de134c231800900de009c03b802d143500ae012803c804f172c05a8a5a804b028c053824b004a00ac076802700be0ad416882cb13660acc54481a102660bb44d0826301121ec44818833023616fa044c29f0f36188c3fa405f8146029c012802b01da009c31c81a100be1012012c02b0146) (ReplayFast.packedGroup 6 0x1d405c882f118a229c02080050886116c00580150841006e3ee87d90a461f9a00cc0070172060c01d40078002026c0038001017200dc058801903ea0094414803100de076c1458a85064e00ec03a80ea803302e401b80b9004a01bc00e80b9006201ec0ea8018800302e40008833003621f2000c0b90f6220cc482887d0052241c0b188e5100600b40008200803f02e402380a28037001c05c82d9006e1ec400f801500de00d401c804d003607040ac804a809b0b4c14140398b760ce402a403585b20e0c24a86bd074a0efc13f80ae805b001c05c80150126007e094833900c1006e30a833900cd001e003801b0302016405c86fb0062174a00dc02d014e02e400d801f10fa074c03e84331419007e00d8007003d006e016801b017200a4334822d009e08e404c402d803600a4003804d04ce00d401c80b9006e029c01683370236236448080c3119a239443e8045012a017201cc09b006b029c00381d7005a02e401480370236044c00d89a914c6014c0278af10c72133c01a848f0b520e3c01c80150192020c0d24053800e00aa026c0070056029c003801b054602e443e890100ae283a00dc2d1009a0fec00d404d856a02e40148037000e029c0268053023600b416888030c82273c0d54053809a02e4419404d800e00ac10f40398c86020c31e401f80560a8a00dc0b9005200dc00b82a304d9001e00f801b000e0fec06183ef07f208b40ab803902b2023201cc9a304e20e0c155823a800f001c00d80a7017207d40af81b70f7a02b200dc029003e006c09d80c1139a0fec0ab803907360f6201cc0070a16041c0e6804d1325007e05c8024803702e401b811b101d006600c8829014e024200cc0a7009e08c401480370012007c414806300a60614506801b0031007e4148029006e013c11880a7001210cc50680390036006400f80310ded0066058808b0c72068408d80ab0032088c22484b3062e1f7a049c029006d0246067817b033d016e1628a60805b016c016406780b6019a047c05b0165020602d82ac80ff016c0a0407d80b604fa03dc05b025d01de02d821080e7016c0f6407180b6059a037c05b0f4901b602d81c880d7016c132406380b622ba030c05b0369017e02d85e080b3016c2f8405580b616da029c05b0edd0096007815b001e0d9c012805302c600ea029c05b0046060c14c8245083e054416f8241150a00a4115402586ce008c01488f70f16060c3d381d904de1af40a9832f04720832007c05b023e0564007890501620cec0c18025048a08f41e1816d05160d92028c647009f016c07e404b918a232c1358870808f046c3d640379206016c440809b1212058c399824511d21f9403a81190a46107c02388cf12b623f2019c1a1002e049a011c191029e040458e8122803b00cc01b818f0bd6002402d871f00221c8c21485190a36013c25884df0e0a059c03d8a0d00720dac10a8023003a006c19a808b0876012c227404f831e016c38f80110e4610a426a8a18809b0bdc0a68794806f1c6401ac05b0e3e01940c785eb08b21c34367403380b6063c11880290e3e009415482170455008e02d863f0bd61c7c011802908662b241668a7100ca1c8c017871c8047135422a8167031e00cc00a8682801b0b144e084d109ba25bc267848f09b610ac0f083e90e4e01fc26683cd031a004c1f3837d00c60884220801d0019004602d8037009a0ad40118011002e06844f980350a9d0136014803d800e0f4201bc007078e0eac1d8802914460164512825d09d602a2011c0230056002405381bf009e00a400b81a1000e0f4415a8b0d05c500d6014806d05260a7a008c01101721712008c023014e109c0158029002e068402d8035007a181c03f842f086600e426784d1006e007400d848f12de00bc30282bb079e0a9c041804d03fa004407884b4807b008c0158029002e0684003803d0f0a013c03d84330ea614ac033403d806a008c303842f09aa115401980150b8900d600486070052001c1e88023002e068415a89cf0b8900be0038a248047029c21f8029000e00ac0538193056a02e4213801703421d1c07682e309a61354231845500f2008c2d9800908ea01da015c0170342029c01580b9005e00d431c863e806b00a400380a703260ad42138017034202e4171846509aa063c22a801512d21d3a017c02b0172029c0148017000e016c0e683d1056a00c400b81a1000e00d406d802f05c6069409b84cf01f2123c0418a25019100d607986450df618b2018c05b00bd00be00a89cf09221c4a015c0a70052005c0d0802b0d0618e41888166805710fc00b81a1000e016c0e680b30d020f44219807f056a0a544da40238c7229aa00bc0070052083a003c39d002e00a40118387000d008e1df8115005e01f402180fc802f0e64018801707da00944f18268802f005c1f683fb00460dfc48e4023802e0fec02a8399014e266c06084ff00aa029c3b6839d03a61bec58c401780c2008c02880a703ae00d402a80530732005c4d7899b06b60d2c1fd82b5073a0e441f1803d037206b417184d3099e131425f84b7099205c413b825100561bcc37186dd0dd605945328217040627e452386f1039e1bba015c25105c6133c25b801f00d604e401581c70eba08dc2608203042e291c4fc89aa80d7007c12c82e2807b075c09e805305c6134c26784d5097e))) (q (q (ReplayFast.packedGroup 5 0x17c4fb8012802300440034015801607d401340118002000a005c01f003a00540058007037605ec4f98012801700540f780010022029c00582b900da19dc043804e802b004405380150bc9004600e81ef0002051421f801113d619f200ec05f002b05ec003400b801200140d4814503fe009a004c01d000a007c0148009005a10cc000802b007a002c15a82e5000d00260008829005a001421483cd03ae00540a4801f03ea07e400381a1017a06bc102842f099e1354247845500620a7431a800900d204940ac81630312287c0bb8319016a03ec2e74031805a001c0d78205003e075c1e681710c5e105449a83910a4e0ad44784015802a00b6000866e8057000433e401f803e000433d4027800219c200fc00702fe007600085bc803705fc003400f82b6003a00cc28f0b89005e0e68016802b119c0034013800205d2006c139069e13bc1b74007800205e42df8009000200140bc80070032005400e816115622c743354007802a0074050802b00021a4400f801b087e0eec2df8179000a00644e084d112de133c24780e50a22144c00380130d16009c3408727130a01140064027800e000434382c702f200144f483710d0a085c154401386660cd44e084d109ba25bc26784c9096e1ba452e83cb092e2774024801313220e541bd84f3096611dc1778439043209541048a64803f00040bc80050032270426a84df0866270c335801b087e005400e85bf01ca00a40fa8b1d034200dc33f81e3004d006600c801b802a007a00cc015003a0004014843f08ba0aec345802f0032006c0394019800200a40178065000e1a1c164839102f20ef40024015800e0004343802903de2acc00a801900f2117200cc015056a07bc002800102f22acc2df81ff15ce06841d8893b02d9005600085bf03de00140bc8ab315ce0ec40b680bd13e600cc053808503420292003c00102f2001c21f8015000a00640d089f3003d00660008007087e006400fc8290039006e58e8ab080330054002800102f2001c21f81ef13e62a640328017010a16fc57383b102ba05b200ac2c1000e000421f80a70d21002e00b81d1087d001e0058015003a001c03280db000a0b0c4bd84db0942022c00c803313e5006600e819f00e2142200ac1f5034200040bc87850b7d002e003802b00c9001e00580010cfe00041dd8007163a0ada005c00104f5001e0008076800b023c000c0290002001c05c803703061e4c00f8213017220c408d88d48003000404d80190172009400280b901d6008c00d40058172001c01b800b0112008c002400b8002060c05c809b0426002c4188023022622ca005c2130306231c291833a800b) (ReplayFast.packedGroup 3 0x340048043002a093400e84fa801300640008005085220a421f82cd09ae003400487b1000a000402d80270b8d002600c8007004a007c004800102e5002600c8007004a0f8c41481f503b60024021828a801300640fa83e303b600640fa804f00120044011819706fe003a012c0050852002a00cc019008600ac040800702fe05c4035802d00fd006600380250002006442481b08033006457381e8804b026c012400980a20022016c609001100ae08e806c804f1c34004401f963a002200ec0ff00110056095800880230d8c004400b885e135c00640098016009c00a8009039a00ac00880150012072c0d085bd0b5a)) (q (ReplayFast.packedGroup 2 0x640008009000e10cc005800c8013001400c8001086620a421f8009000e00a4005842f003e13444b7800f0ba20a4c00b8021007e170a007c01903ea0684000802902e2263c350802f0d3500260008019000e0024012800d803e05ca004c019000a000421483e3105207d40fc843f03b602fc1ed82cd09ae) (ReplayFast.packedGroup 1 0x400480130006006c0b540038006001400c8001000e20a421f8009002610cc014803d002e0ad4172814a800700040048013000e000c0be4009800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16235 : (runProg 6 (evenMask 217) (s16235,get4 s16235 0) p16235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h28 h36 h40 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u116 (R u113 (R u82 Z2571 82) 113) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90) u114 114)
  have u66 := (R (R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u82 Z1000 82) 84) 116)
  have u68 := (R u116 (R u84 (R u82 Z1012 82) 84) 116)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have good : Claims4 f s16235 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6847 u68 68) u98 98),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1737 u2 2) u38 38),(R Z3225 u128 128),(R Z5004 u76 76)⟩,⟨⟨(R u15 Z622 15),(R (R Z7093 u74 74) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2174,Z3536,(R (R Z5328 u86 86) u90 90)⟩,⟨⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R Z7557 u44 44) u88 88),(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,(R u116 (R u113 Z2621 113) 116),Z3868,Z5500⟩,⟨(R u28 Z1413 28),(R u113 Z2943 113),Z4831,(R Z6058 u70 70)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6936 u70 70) u98 98),(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1923 u69 69) u97 97),(R u127 Z3260 127),(R Z5076 u86 86)⟩,⟨⟨Z695,(R Z7159 u74 74),Z695,Z695⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3619,(R Z5351 u86 86)⟩,⟨⟨Z1153,(R Z7716 u40 40),Z1153,Z1153⟩,(R u113 Z2732 113),(R (R Z4735 u76 76) u86 86),(R Z5540 u90 90)⟩,⟨Z1500,(R (R Z3013 u90 90) u114 114),Z4888,(R Z6394 u88 88)⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u88 88),(R (R Z6985 u40 40) u70 70),(R (R (R Z405 u68 68) u70 70) u88 88),(R (R (R Z405 u68 68) u70 70) u88 88)⟩,Z2015,Z3325,(R Z5108 u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z7439 u44 44),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u48 Z2360 48),Z3716,(R Z5402 u86 86)⟩,⟨Z1202,Z2781,Z4766,Z5603⟩,⟨Z1516,Z3100,(R (R Z4939 u76 76) u86 86),(R (R (R Z6743 u44 44) u68 68) u74 74)⟩⟩,⟨⟨⟨Z512,(R (R Z7027 u44 44) u70 70),Z512,Z512⟩,(R (R Z2133 u73 73) u97 97),Z3420,Z5173⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z7524 u40 40) u88 88) u98 98),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z3810,Z5441⟩,⟨(R u28 Z1301 28),(R u127 Z2850 127),Z4801,Z5731⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3166 127),(R Z4963 u76 76),(R (R (R Z6799 u40 40) u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u36 Z159 36),(R Z6873 u68 68),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1785,(R u63 Z3232 63),(R Z5010 u76 76)⟩,⟨⟨(R u79 Z660 79),(R Z7119 u74 74),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R Z2188 u74 74) u98 98),Z3559,(R (R Z5334 u86 86) u90 90)⟩,⟨⟨Z1078,(R Z7566 u88 88),Z1078,Z1078⟩,(R u113 Z2634 113),Z3881,(R Z5514 u90 90)⟩,⟨Z1469,(R u113 Z2955 113),Z4842,(R Z6166 u74 74)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6944 u70 70),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u102 (R Z1971 u98 98) 102),(R u63 Z3266 63),(R Z5086 u86 86)⟩,⟨⟨(R Z721 u70 70),(R (R (R Z7313 u40 40) u83 83) u88 88),(R Z721 u70 70),(R Z721 u70 70)⟩,Z2326,Z3637,(R Z5361 u86 86)⟩,⟨⟨(R (R Z1177 u83 83) u88 88),(R (R Z7759 u44 44) u98 98),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,(R u113 Z2743 113),(R Z4739 u76 76),(R Z5565 u90 90)⟩,⟨Z1504,(R u63 Z3037 63),Z4903,(R (R (R Z6713 u68 68) u70 70) u74 74)⟩⟩,⟨⟨⟨Z460,(R (R Z6995 u70 70) u98 98),Z460,Z460⟩,(R u102 Z2059 102),Z3372,(R Z5114 u90 90)⟩,⟨⟨(R u79 Z749 79),(R (R Z7494 u40 40) u88 88),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2380,Z3733,(R Z5415 u86 86)⟩,⟨Z1259,(R (R Z2801 u86 86) u114 114),(R Z4786 u86 86),Z5633⟩,⟨Z1520,Z3124,(R (R Z4945 u76 76) u86 86),(R (R (R Z6769 u68 68) u83 83) u98 98)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R Z7068 u74 74) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2144,Z3455,Z5186⟩,⟨⟨(R u79 Z786 79),(R (R Z7529 u88 88) u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z3826,Z5452⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z2880 u40 40) u52 52),Z4811,Z5740⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3201,(R (R Z4967 u76 76) u90 90),(R (R Z6808 u68 68) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R (R (R Z6891 u70 70) u74 74) u98 98),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R (R Z1815 u67 67) u97 97) u100 100),(R u63 Z3238 63),(R Z5039 u76 76)⟩,⟨⟨Z682,(R (R Z7133 u74 74) u98 98),Z682,Z682⟩,Z2217,Z3591,(R (R Z5339 u86 86) u90 90)⟩,⟨⟨Z1085,(R (R Z7690 u40 40) u98 98),Z1085,Z1085⟩,(R u116 (R u84 Z2691 84) 116),(R (R Z4257 u86 86) u90 90),(R Z5525 u90 90)⟩,⟨Z1478,Z2965,Z4852,(R Z6294 u88 88)⟩⟩,⟨⟨⟨(R Z375 u40 40),(R (R Z6950 u70 70) u88 88),(R Z375 u40 40),(R Z375 u40 40)⟩,Z1977,(R u63 (R u48 Z3270 48) 63),Z5091⟩,⟨⟨(R u15 Z728 15),(R (R Z7401 u88 88) u98 98),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2345,Z3656,(R Z5367 u86 86)⟩,⟨⟨Z1185,(R Z7781 u40 40),Z1185,Z1185⟩,Z2753,(R Z4749 u76 76),(R Z5570 u90 90)⟩,⟨Z1508,(R u127 Z3051 127),(R Z4908 u76 76),(R (R (R Z6724 u40 40) u68 68) u70 70)⟩⟩,⟨⟨⟨Z472,(R (R Z7002 u40 40) u70 70),Z472,Z472⟩,Z2083,Z3392,Z5131⟩,⟨⟨(R u79 Z755 79),(R Z7500 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u102 Z2391 102),Z3759,(R Z5423 u90 90)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u63 Z2826 63),(R Z4792 u86 86),Z5656⟩,⟨Z1542,(R u127 Z3151 127),(R (R Z4951 u76 76) u86 86),(R Z6782 u68 68)⟩⟩,⟨⟨⟨(R u28 Z573 28),(R (R Z7082 u74 74) u88 88),(R u28 Z573 28),(R u28 Z573 28)⟩,Z2154,Z3462,(R Z5316 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7537 u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R u113 Z2530 113),Z3832,Z5459⟩,⟨(R u28 Z1397 28),(R (R Z2885 u40 40) u52 52),(R Z4818 u90 90),Z5840⟩,⟨(R u28 Z1617 28),Z3211,(R (R Z4976 u76 76) u90 90),(R (R Z6832 u40 40) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R (R Z6896 u44 44) u70 70) u74 74),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,(R Z1894 u38 38),(R u127 Z3254 127),(R Z5055 u76 76)⟩,⟨⟨Z691,(R Z7143 u74 74),Z691,Z691⟩,Z2240,Z3613,(R Z5346 u86 86)⟩,⟨⟨Z1092,(R Z7700 u44 44),Z1092,Z1092⟩,(R u49 Z2707 49),(R Z4377 u90 90),(R Z5534 u90 90)⟩,⟨Z1495,Z2992,Z4857,(R Z6358 u88 88)⟩⟩,⟨⟨⟨(R Z379 u40 40),(R (R Z6966 u44 44) u70 70),(R Z379 u40 40),(R Z379 u40 40)⟩,Z2004,Z3317,Z5100⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z7422,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u48 Z2351 48),Z3684,(R Z5372 u86 86)⟩,⟨Z1192,Z2768,(R Z4754 u90 90),(R Z5585 u90 90)⟩,⟨Z1512,(R u127 Z3063 127),(R Z4919 u76 76),(R (R Z6737 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R Z7018 u40 40) u70 70),(R Z481 u2 2),(R Z481 u2 2)⟩,Z2112,Z3399,Z5145⟩,⟨⟨(R u15 Z761 15),(R (R Z7517 u44 44) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2397 u112 112),Z3763,(R Z5429 u90 90)⟩,⟨(R u28 Z1291 28),(R u127 Z2841 127),(R Z4797 u86 86),Z5699⟩,⟨(R Z1550 u86 86),(R u127 Z3162 127),(R Z4955 u76 76),(R (R Z6793 u68 68) u88 88)⟩⟩,⟨⟨⟨Z618,(R (R (R Z7088 u40 40) u74 74) u88 88),Z618,Z618⟩,(R Z2162 u44 44),Z3498,(R Z5324 u86 86)⟩,⟨⟨Z1025,(R (R Z7551 u40 40) u88 88),Z1025,Z1025⟩,(R u49 Z2546 49),Z3854,Z5486⟩,⟨(R u28 Z1404 28),(R (R Z2909 u88 88) u128 128),(R Z4823 u90 90),(R (R Z5974 u68 68) u88 88)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z3221,(R Z4984 u76 76),(R (R Z6839 u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z6864 u40 40) u44 44) u68 68),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1765,(R Z3226 u128 128),(R Z5005 u76 76)⟩,⟨⟨(R u15 Z634 15),(R (R Z7094 u74 74) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z2184 u74 74) u98 98),Z3540,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z7559 u44 44) u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u116 (R u113 Z2622 113) 116),Z3873,Z5506⟩,⟨(R u28 (R Z1418 u20 20) 28),(R u113 Z2946 113),Z4835,(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6937 u70 70),(R u15 Z320 15),(R u15 Z320 15)⟩,(R u102 Z1952 102),(R u127 Z3261 127),(R Z5077 u86 86)⟩,⟨⟨Z697,(R (R Z7163 u44 44) u74 74),Z697,Z697⟩,(R (R (R Z2294 u76 76) u100 100) u112 112),Z3620,(R Z5352 u86 86)⟩,⟨⟨Z1154,(R Z7723 u44 44),Z1154,Z1154⟩,(R u113 Z2733 113),(R Z4736 u76 76),(R Z5541 u90 90)⟩,⟨Z1501,(R (R Z3015 u90 90) u114 114),Z4895,(R Z6398 u88 88)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z6987 u44 44) u70 70),(R u1 Z411 1),(R u1 Z411 1)⟩,Z2027,Z3351,(R Z5110 u90 90)⟩,⟨⟨(R u79 Z746 79),Z7442,(R u79 Z746 79),(R u79 Z746 79)⟩,(R u48 Z2361 48),Z3718,(R Z5405 u86 86)⟩,⟨(R Z1203 u20 20),(R u102 Z2782 102),Z4767,Z5605⟩,⟨Z1517,(R u116 Z3105 116),(R (R Z4940 u76 76) u86 86),(R (R Z6744 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z513 15),(R (R Z7029 u44 44) u70 70),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z2134 u73 73) u97 97),Z3434,Z5175⟩,⟨⟨(R u15 Z766 15),(R (R Z7525 u88 88) u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z3813,Z5443⟩,⟨(R u28 Z1304 28),(R u127 Z2852 127),Z4802,Z5732⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3177,(R Z4964 u76 76),(R (R (R Z6801 u44 44) u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R Z6876 u44 44) u68 68),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R (R Z1812 u97 97) u100 100),(R u63 Z3233 63),(R Z5011 u76 76)⟩,⟨⟨Z671,(R (R Z7121 u40 40) u74 74),Z671,Z671⟩,(R (R Z2211 u44 44) u47 47),Z3561,(R (R Z5335 u86 86) u90 90)⟩,⟨⟨Z1079,Z7587,Z1079,Z1079⟩,(R u116 Z2678 116),Z3882,(R Z5518 u90 90)⟩,⟨Z1470,(R u113 Z2956 113),Z4846,(R (R Z6238 u83 83) u88 88)⟩⟩,⟨⟨⟨Z353,(R (R Z6946 u70 70) u88 88),Z353,Z353⟩,(R u102 (R (R Z1973 u70 70) u98 98) 102),(R u63 (R u48 Z3267 48) 63),(R Z5087 u86 86)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R Z7331 u83 83),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,Z2342,Z3639,(R Z5362 u86 86)⟩,⟨⟨(R Z1179 u88 88),(R (R Z7761 u44 44) u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2744 113),(R Z4740 u76 76),(R Z5566 u90 90)⟩,⟨Z1505,(R u127 Z3045 127),(R (R Z4905 u76 76) u86 86),(R (R Z6716 u68 68) u70 70)⟩⟩,⟨⟨⟨Z463,(R (R (R Z6996 u44 44) u70 70) u98 98),Z463,Z463⟩,(R u102 Z2060 102),Z3373,Z5116⟩,⟨⟨(R u79 Z751 79),(R Z7495 u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z2382 102),Z3735,(R Z5416 u86 86)⟩,⟨Z1260,Z2806,(R Z4787 u86 86),Z5635⟩,⟨Z1529,(R u63 Z3127 63),(R (R Z4947 u76 76) u86 86),(R (R (R Z6774 u44 44) u68 68) u83 83)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z7071 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2145,Z3456,(R (R Z5313 u86 86) u90 90)⟩,⟨⟨(R u79 Z787 79),(R (R Z7530 u88 88) u98 98),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u49 Z2514 49),Z3829,Z5456⟩,⟨(R Z1390 u92 92),(R (R Z2882 u40 40) u52 52),(R Z4813 u90 90),Z5744⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3208,(R (R Z4968 u76 76) u90 90),(R (R Z6813 u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨Z249,(R (R Z6892 u70 70) u74 74),Z249,Z249⟩,(R u36 Z1822 36),(R u63 Z3241 63),(R Z5040 u76 76)⟩,⟨⟨Z688,(R (R Z7135 u74 74) u98 98),Z688,Z688⟩,Z2223,Z3593,(R Z5341 u86 86)⟩,⟨⟨Z1086,(R (R Z7692 u44 44) u98 98),Z1086,Z1086⟩,(R u116 (R (R Z2694 u100 100) u114 114) 116),(R (R Z4259 u86 86) u90 90),(R Z5529 u90 90)⟩,⟨Z1480,Z2984,Z4853,Z6306⟩⟩,⟨⟨⟨(R Z376 u40 40),(R (R (R Z6954 u44 44) u70 70) u88 88),(R Z376 u40 40),(R Z376 u40 40)⟩,(R (R Z1998 u40 40) u47 47),(R u63 (R u48 Z3272 48) 63),Z5095⟩,⟨⟨(R u15 Z731 15),(R Z7402 u88 88),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2347,Z3661,(R Z5368 u86 86)⟩,⟨⟨Z1186,(R Z7789 u44 44),Z1186,Z1186⟩,Z2755,(R Z4750 u76 76),(R Z5575 u90 90)⟩,⟨Z1509,(R u127 Z3056 127),(R Z4910 u76 76),(R (R (R Z6726 u44 44) u68 68) u70 70)⟩⟩,⟨⟨⟨Z475,(R (R Z7004 u44 44) u70 70),Z475,Z475⟩,Z2084,Z3394,Z5135⟩,⟨⟨Z758,(R (R Z7512 u88 88) u98 98),Z758,Z758⟩,(R u102 Z2392 102),Z3760,(R Z5424 u90 90)⟩,⟨(R (R (R Z1285 u73 73) u81 81) u90 90),(R u127 Z2834 127),(R Z4793 u86 86),Z5660⟩,⟨(R (R Z1547 u86 86) u90 90),(R u127 Z3152 127),(R (R Z4952 u76 76) u90 90),(R (R Z6783 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u28 Z577 28),(R (R Z7084 u74 74) u88 88),(R u28 Z577 28),(R u28 Z577 28)⟩,Z2155,Z3464,(R Z5319 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7538 u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u113 Z2531 113),Z3842,Z5461⟩,⟨(R u28 Z1398 28),(R u116 Z2886 116),(R Z4819 u90 90),Z5846⟩,⟨Z1630,Z3212,(R (R Z4977 u76 76) u90 90),(R (R Z6834 u44 44) u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z302 15),(R (R Z6900 u70 70) u74 74),(R u15 Z302 15),(R u15 Z302 15)⟩,(R u102 Z1899 102),(R u127 Z3257 127),(R Z5073 u86 86)⟩,⟨⟨Z692,(R Z7144 u74 74),Z692,Z692⟩,Z2241,Z3614,(R Z5347 u86 86)⟩,⟨⟨Z1096,Z7703,Z1096,Z1096⟩,(R u49 Z2719 49),(R Z4379 u90 90),(R Z5535 u90 90)⟩,⟨Z1496,Z2997,Z4858,(R (R Z6362 u88 88) u98 98)⟩⟩,⟨⟨⟨(R (R (R Z400 u68 68) u70 70) u88 88),(R Z6970 u70 70),(R (R (R Z400 u68 68) u70 70) u88 88),(R (R (R Z400 u68 68) u70 70) u88 88)⟩,Z2006,Z3321,(R Z5102 u90 90)⟩,⟨⟨(R u79 Z742 79),(R Z7434 u98 98),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u48 Z2352 48),Z3686,(R Z5394 u86 86)⟩,⟨Z1196,(R Z2774 u38 38),Z4757,(R Z5586 u90 90)⟩,⟨Z1513,Z3071,(R Z4920 u76 76),(R (R (R Z6738 u68 68) u74 74) u98 98)⟩⟩,⟨⟨⟨(R Z483 u2 2),(R (R Z7021 u40 40) u70 70),(R Z483 u2 2),(R Z483 u2 2)⟩,Z2115,Z3412,Z5146⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z7518 u88 88),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u127 (R u79 Z2443 79) 127),Z3764,(R Z5430 u90 90)⟩,⟨(R u28 Z1292 28),(R u127 Z2846 127),(R Z4798 u86 86),Z5725⟩,⟨(R (R Z1551 u86 86) u90 90),(R u127 Z3163 127),(R Z4958 u76 76),(R (R Z6795 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u15 Z619 15),(R (R Z7089 u74 74) u88 88),(R u15 Z619 15),(R u15 Z619 15)⟩,Z2163,Z3505,(R Z5325 u86 86)⟩,⟨⟨Z1046,(R (R Z7552 u44 44) u88 88),Z1046,Z1046⟩,(R u49 Z2547 49),Z3860,Z5491⟩,⟨(R u28 Z1406 28),(R u49 Z2920 49),(R Z4824 u90 90),(R (R Z6038 u70 70) u83 83)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3222,(R Z4988 u76 76),(R (R Z6842 u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6868 u40 40) u68 68),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u36 Z1770 36),(R Z3227 u128 128),(R Z5007 u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z7106 u74 74),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z2186 u74 74) u98 98),Z3546,(R (R Z5332 u86 86) u90 90)⟩,⟨⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R Z7560 u44 44) u88 88),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,(R u116 (R u113 Z2623 113) 116),Z3874,Z5508⟩,⟨Z1447,(R u113 Z2947 113),Z4836,(R (R Z6106 u74 74) u83 83)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z6939 u40 40) u70 70),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u102 Z1953 102),(R (R u127 Z3263 127) u128 128),(R Z5081 u86 86)⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z7166 u44 44) u74 74),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,(R Z2318 u47 47),Z3632,(R Z5356 u86 86)⟩,⟨⟨Z1171,(R (R (R Z7749 u40 40) u44 44) u98 98),Z1171,Z1171⟩,(R u113 Z2738 113),(R (R Z4737 u76 76) u90 90),(R Z5559 u90 90)⟩,⟨Z1502,(R (R Z3016 u90 90) u114 114),Z4896,(R Z6494 u98 98)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z6990 u70 70),(R u1 Z414 1),(R u1 Z414 1)⟩,Z2028,Z3353,(R Z5112 u90 90)⟩,⟨⟨(R u79 Z747 79),(R (R Z7491 u88 88) u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u48 Z2364 48),Z3719,(R Z5406 u86 86)⟩,⟨Z1235,(R u102 Z2787 102),(R Z4784 u86 86),Z5606⟩,⟨Z1518,(R u116 Z3111 116),(R (R Z4941 u76 76) u86 86),(R (R Z6746 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z517 15),(R (R Z7057 u74 74) u83 83),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z2135 u73 73) u97 97),Z3451,Z5177⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R (R Z7526 u44 44) u88 88) u98 98),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3817,Z5447⟩,⟨(R u28 Z1343 28),Z2855,Z4806,Z5735⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3199,(R Z4965 u76 76),(R (R Z6804 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R Z6883 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),(R u63 Z3234 63),(R Z5029 u76 76)⟩,⟨⟨Z676,(R (R Z7123 u44 44) u74 74),Z676,Z676⟩,(R (R Z2212 u44 44) u47 47),Z3581,(R (R Z5337 u86 86) u90 90)⟩,⟨⟨Z1080,Z7611,Z1080,Z1080⟩,(R u116 (R u84 Z2680 84) 116),(R Z3985 u86 86),(R Z5519 u90 90)⟩,⟨Z1471,(R u113 Z2958 113),Z4847,(R Z6242 u83 83)⟩⟩,⟨⟨⟨Z356,(R (R Z6948 u70 70) u88 88),Z356,Z356⟩,(R u102 (R (R Z1975 u70 70) u98 98) 102),(R u63 Z3268 63),(R Z5088 u90 90)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R Z7398 u88 88),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,Z2343,Z3641,(R Z5365 u86 86)⟩,⟨⟨(R (R Z1180 u83 83) u88 88),(R (R Z7762 u44 44) u98 98),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,(R u113 Z2745 113),(R Z4744 u76 76),(R Z5567 u90 90)⟩,⟨Z1506,(R u127 Z3049 127),(R Z4906 u76 76),(R (R (R Z6717 u68 68) u70 70) u88 88)⟩⟩,⟨⟨⟨Z465,(R (R Z6999 u70 70) u98 98),Z465,Z465⟩,(R u102 Z2072 102),Z3375,Z5120⟩,⟨⟨(R u79 Z753 79),(R (R Z7496 u44 44) u88 88),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u102 Z2383 102),Z3756,(R Z5418 u90 90)⟩,⟨Z1274,(R u63 Z2814 63),(R Z4788 u86 86),Z5637⟩,⟨Z1530,(R u63 Z3128 63),(R (R Z4949 u76 76) u86 86),(R (R Z6777 u68 68) u83 83)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R (R Z7077 u44 44) u74 74),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2146,Z3458,(R Z5314 u86 86)⟩,⟨⟨(R u79 Z792 79),(R (R Z7532 u40 40) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u49 Z2515 49),Z3830,Z5457⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z2883 u40 40),(R Z4814 u90 90),Z5750⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3209,(R (R Z4971 u76 76) u90 90),(R Z6816 u68 68)⟩⟩⟩,⟨⟨⟨⟨Z261,(R (R (R Z6894 u40 40) u70 70) u74 74),Z261,Z261⟩,(R (R (R (R u36 Z1844 36) u40 40) u44 44) u52 52),(R u63 (R Z3247 u47 47) 63),(R Z5041 u76 76)⟩,⟨⟨Z689,(R (R Z7136 u74 74) u98 98),Z689,Z689⟩,Z2224,Z3595,(R Z5344 u86 86)⟩,⟨⟨Z1090,(R Z7695 u98 98),Z1090,Z1090⟩,Z2700,(R Z4269 u86 86),(R Z5530 u90 90)⟩,⟨Z1481,Z2989,Z4854,(R Z6310 u98 98)⟩⟩,⟨⟨⟨(R Z377 u40 40),(R (R Z6955 u70 70) u88 88),(R Z377 u40 40),(R Z377 u40 40)⟩,(R (R Z2001 u40 40) u47 47),(R u63 Z3273 63),Z5096⟩,⟨⟨(R u15 Z732 15),(R Z7407 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2348,Z3665,(R Z5370 u86 86)⟩,⟨⟨Z1190,(R Z7836 u44 44),Z1190,Z1190⟩,Z2764,(R Z4752 u86 86),(R Z5579 u90 90)⟩,⟨Z1510,(R u127 Z3057 127),(R Z4914 u76 76),(R (R Z6729 u68 68) u70 70)⟩⟩,⟨⟨⟨Z478,(R Z7007 u70 70),Z478,Z478⟩,Z2107,Z3395,Z5140⟩,⟨⟨(R u15 Z759 15),(R Z7513 u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2393,Z3761,(R Z5426 u90 90)⟩,⟨(R (R (R Z1286 u73 73) u81 81) u90 90),(R u127 Z2837 127),(R Z4794 u86 86),Z5662⟩,⟨(R (R Z1548 u86 86) u90 90),(R u127 Z3153 127),(R Z4953 u76 76),(R (R Z6788 u44 44) u68 68)⟩⟩,⟨⟨⟨(R u28 Z579 28),(R (R (R Z7085 u74 74) u88 88) u98 98),(R u28 Z579 28),(R u28 Z579 28)⟩,Z2156,Z3465,(R Z5320 u86 86)⟩,⟨⟨(R Z941 u20 20),(R (R Z7546 u40 40) u88 88),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u113 Z2534 113),Z3847,Z5462⟩,⟨(R u28 Z1400 28),(R u116 Z2891 116),(R Z4820 u90 90),Z5851⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z3213,(R (R Z4978 u76 76) u90 90),(R Z6837 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z305 15),(R (R Z6932 u70 70) u88 88),(R u15 Z305 15),(R u15 Z305 15)⟩,(R u102 Z1900 102),(R u127 Z3258 127),(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z693,(R (R Z7154 u40 40) u74 74),Z693,Z693⟩,Z2271,Z3617,(R Z5349 u86 86)⟩,⟨⟨Z1129,(R (R Z7713 u40 40) u44 44),Z1129,Z1129⟩,(R u113 Z2727 113),(R Z4395 u90 90),(R Z5537 u90 90)⟩,⟨Z1497,Z3003,Z4886,(R (R Z6376 u40 40) u88 88)⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u88 88),(R (R Z6982 u70 70) u98 98),(R (R (R Z402 u68 68) u70 70) u88 88),(R (R (R Z402 u68 68) u70 70) u88 88)⟩,Z2009,Z3323,(R Z5103 u90 90)⟩,⟨⟨(R u79 Z743 79),Z7435,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2355,Z3697,(R Z5395 u86 86)⟩,⟨Z1197,(R Z2776 u38 38),Z4761,Z5591⟩,⟨Z1514,(R (R Z3092 u44 44) u52 52),(R (R Z4937 u76 76) u86 86),(R (R (R Z6741 u40 40) u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R Z7022 u44 44) u70 70),(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z2130 u97 97),Z3417,Z5147⟩,⟨⟨(R u15 Z763 15),(R Z7520 u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u127 (R u79 Z2446 79) 127),Z3765,Z5432⟩,⟨Z1298,(R u127 Z2847 127),(R Z4799 u90 90),Z5729⟩,⟨(R (R Z1552 u86 86) u90 90),(R u127 Z3164 127),(R Z4959 u76 76),(R (R (R Z6796 u68 68) u88 88) u98 98)⟩⟩,⟨⟨⟨(R u15 Z620 15),(R (R (R Z7090 u44 44) u74 74) u88 88),(R u15 Z620 15),(R u15 Z620 15)⟩,Z2165,Z3517,(R Z5326 u86 86)⟩,⟨⟨Z1048,(R Z7555 u88 88),Z1048,Z1048⟩,(R u49 Z2549 49),Z3861,Z5493⟩,⟨(R u28 Z1407 28),(R u49 Z2921 49),(R Z4825 u90 90),(R Z6042 u70 70)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3223,(R Z4989 u76 76),(R (R (R Z6843 u44 44) u68 68) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u36 Z150 36),(R (R Z6869 u44 44) u68 68),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u36 Z1772 36),(R Z3229 u128 128),(R Z5009 u76 76)⟩,⟨⟨(R u79 Z648 79),(R (R Z7118 u74 74) u98 98),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z2187 u74 74) u98 98),Z3553,(R (R Z5333 u86 86) u90 90)⟩,⟨⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R Z7563 u88 88),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,(R u113 Z2632 113),Z3875,(R Z5510 u90 90)⟩,⟨Z1468,(R u113 Z2953 113),Z4838,(R (R Z6114 u74 74) u88 88)⟩⟩,⟨⟨⟨(R u79 Z335 79),(R (R Z6941 u44 44) u70 70),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u102 Z1964 102),(R u63 Z3265 63),(R Z5085 u86 86)⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R (R Z7310 u83 83) u88 88) u98 98),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,(R Z2319 u47 47),Z3635,(R Z5360 u86 86)⟩,⟨⟨(R (R Z1176 u83 83) u88 88),(R (R Z7754 u44 44) u98 98),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,(R u113 Z2739 113),(R Z4738 u76 76),(R Z5564 u90 90)⟩,⟨Z1503,(R u63 Z3025 63),Z4901,(R Z6562 u98 98)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R (R Z6994 u40 40) u70 70) u98 98),(R u1 Z415 1),(R u1 Z415 1)⟩,Z2029,Z3359,(R Z5113 u90 90)⟩,⟨⟨(R u79 Z748 79),(R Z7492 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u102 Z2379 102),Z3721,(R Z5409 u86 86)⟩,⟨Z1236,(R u102 Z2793 102),(R (R Z4785 u86 86) u90 90),Z5632⟩,⟨Z1519,(R (R Z3120 u92 92) u128 128),(R (R Z4944 u76 76) u86 86),(R (R Z6747 u68 68) u74 74)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z7067 u74 74) u83 83),(R u15 Z518 15),(R u15 Z518 15)⟩,Z2136,Z3452,Z5184⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z7527 u88 88) u98 98),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3823,Z5451⟩,⟨(R (R Z1388 u83 83) u92 92),Z2859,Z4810,Z5736⟩,⟨(R u127 (R u79 Z1589 79) 127),Z3200,(R (R Z4966 u76 76) u90 90),(R (R Z6805 u68 68) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),(R (R (R Z6887 u70 70) u74 74) u88 88),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1814 u67 67) u97 97) u100 100),(R u63 Z3237 63),(R Z5037 u76 76)⟩,⟨⟨Z679,(R (R (R Z7132 u44 44) u74 74) u98 98),Z679,Z679⟩,(R (R Z2214 u44 44) u47 47),Z3589,(R (R Z5338 u86 86) u90 90)⟩,⟨⟨Z1084,(R Z7626 u44 44),Z1084,Z1084⟩,(R u116 (R u84 Z2682 84) 116),(R Z3987 u86 86),(R Z5521 u90 90)⟩,⟨Z1473,Z2961,Z4851,(R Z6290 u83 83)⟩⟩,⟨⟨⟨Z365,(R (R (R Z6949 u70 70) u88 88) u98 98),Z365,Z365⟩,(R u102 (R (R Z1976 u70 70) u98 98) 102),(R u63 Z3269 63),Z5089⟩,⟨⟨(R u15 Z726 15),(R Z7400 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2344,Z3654,(R Z5366 u86 86)⟩,⟨⟨Z1184,(R (R Z7777 u40 40) u44 44),Z1184,Z1184⟩,Z2750,(R Z4748 u76 76),(R Z5569 u90 90)⟩,⟨Z1507,(R u127 Z3050 127),(R (R Z4907 u76 76) u90 90),(R (R Z6720 u68 68) u70 70)⟩⟩,⟨⟨⟨Z471,(R (R Z7000 u70 70) u98 98),Z471,Z471⟩,(R (R Z2081 u100 100) u112 112),Z3380,Z5127⟩,⟨⟨(R u79 Z754 79),(R Z7499 u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2384,Z3758,(R Z5420 u90 90)⟩,⟨(R (R (R Z1282 u73 73) u81 81) u90 90),(R u63 Z2815 63),(R Z4791 u86 86),Z5650⟩,⟨Z1536,(R u63 Z3140 63),(R (R Z4950 u76 76) u86 86),(R (R Z6779 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u28 Z568 28),(R Z7081 u74 74),(R u28 Z568 28),(R u28 Z568 28)⟩,Z2153,Z3460,(R Z5315 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7534 u44 44) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u49 Z2524 49),Z3831,Z5458⟩,⟨(R u28 Z1395 28),(R (R Z2884 u40 40) u52 52),(R Z4815 u90 90),Z5751⟩,⟨Z1606,Z3210,(R (R Z4972 u76 76) u90 90),(R Z6817 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u38 38),(R (R Z6895 u70 70) u74 74),(R (R Z270 u2 2) u38 38),(R (R Z270 u2 2) u38 38)⟩,Z1871,(R u127 Z3253 127),(R Z5054 u76 76)⟩,⟨⟨Z690,(R Z7141 u74 74),Z690,Z690⟩,Z2236,Z3596,(R Z5345 u86 86)⟩,⟨⟨Z1091,(R Z7698 u40 40),Z1091,Z1091⟩,(R u49 Z2706 49),(R Z4271 u86 86),(R Z5531 u90 90)⟩,⟨Z1482,Z2990,Z4856,(R Z6350 u88 88)⟩⟩,⟨⟨⟨(R Z378 u40 40),(R (R Z6957 u70 70) u88 88),(R Z378 u40 40),(R Z378 u40 40)⟩,(R (R Z2002 u40 40) u47 47),(R u63 (R u48 Z3274 48) 63),Z5099⟩,⟨⟨(R u15 Z735 15),(R Z7409 u88 88),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u48 Z2349 48),Z3680,(R Z5371 u86 86)⟩,⟨⟨Z1191,(R Z7845 u44 44),Z1191,Z1191⟩,Z2766,Z4753,(R Z5584 u90 90)⟩,⟨Z1511,(R u127 Z3062 127),(R Z4918 u76 76),(R (R (R Z6734 u68 68) u74 74) u88 88)⟩⟩,⟨⟨⟨(R Z480 u2 2),(R (R Z7016 u40 40) u70 70),(R Z480 u2 2),(R Z480 u2 2)⟩,Z2110,Z3397,Z5141⟩,⟨⟨(R u15 Z760 15),(R (R Z7515 u40 40) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u102 Z2394 102),Z3762,(R Z5428 u90 90)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u127 Z2840 127),(R Z4796 u86 86),Z5690⟩,⟨(R Z1549 u90 90),(R u127 Z3154 127),(R Z4954 u76 76),(R Z6791 u68 68)⟩⟩,⟨⟨⟨(R Z587 u44 44),(R (R Z7086 u74 74) u88 88),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z2159 u44 44),Z3467,(R Z5322 u86 86)⟩,⟨⟨Z1023,(R (R (R Z7547 u40 40) u44 44) u88 88),Z1023,Z1023⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3848,Z5463⟩,⟨(R u28 Z1401 28),(R u116 Z2897 116),(R Z4821 u90 90),(R (R Z5966 u68 68) u83 83)⟩,⟨(R (R Z1656 u88 88) u128 128),Z3220,(R Z4980 u76 76),(R Z6838 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u15 Z308 15),(R Z6935 u70 70),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u102 Z1905 102),(R u127 Z3259 127),(R Z5075 u86 86)⟩,⟨⟨Z694,(R (R Z7158 u44 44) u74 74),Z694,Z694⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3618,(R Z5350 u86 86)⟩,⟨⟨Z1130,(R Z7714 u40 40),Z1130,Z1130⟩,(R u113 Z2731 113),(R Z4733 u76 76),(R Z5539 u90 90)⟩,⟨Z1499,(R Z3012 u114 114),Z4887,(R Z6378 u88 88)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u88 88),(R Z6983 u70 70),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,Z2010,Z3324,(R Z5104 u90 90)⟩,⟨⟨(R u79 Z744 79),(R Z7437 u40 40),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2358,Z3710,(R Z5400 u86 86)⟩,⟨Z1198,(R Z2778 u38 38),Z4765,Z5601⟩,⟨Z1515,(R u116 Z3099 116),(R (R (R Z4938 u76 76) u86 86) u90 90),(R (R Z6742 u68 68) u74 74)⟩⟩,⟨⟨⟨(R Z485 u2 2),(R Z7026 u70 70),(R Z485 u2 2),(R Z485 u2 2)⟩,(R (R Z2131 u73 73) u97 97),Z3418,Z5165⟩,⟨⟨(R u15 Z764 15),(R Z7521 u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u127 (R u79 Z2447 79) 127),Z3774,Z5440⟩,⟨(R u28 Z1300 28),(R u127 Z2849 127),Z4800,Z5730⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3165 127),(R Z4961 u76 76),(R (R Z6798 u68 68) u88 88)⟩⟩,⟨⟨⟨(R u15 Z621 15),(R (R Z7091 u74 74) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2168,Z3524,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z1064,(R Z7556 u88 88),Z1064,Z1064⟩,(R u49 Z2610 49),Z3866,Z5497⟩,⟨(R u28 Z1410 28),(R u113 Z2940 113),Z4827,(R (R Z6046 u70 70) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z3224 u128 128),(R Z4995 u76 76),(R (R Z6846 u68 68) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16235 ok16235)
